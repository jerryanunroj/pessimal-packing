"""Construct and check the finite proof in ordinary Lean modules.

With no phase argument this runs a fresh full proof. For a restartable
or distributed build, run prepare once, blocks in one or more jobs, then
merge. Use the same --work directory for all stages. The optional sample
phase checks the small eight-point subdivision only.
"""
import argparse
import assembly
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

SRC = Path(__file__).resolve().parent
PROJECT = SRC.parent
GEN = PROJECT.parent/'universal'
BATCH = 48
MOD_PARTS = ['olean','olean.private','olean.server','ir','ir.sig']
CHECKER = ['Box','Digits','Forms','Rows','Tree']
TOOLS = ['Emit.lean','Parallel.lean','Threads.in','slices.cpp']
BASE = {'propext','Classical.choice','Quot.sound'}

def say(*s):
    print(*s,flush=True)

def ensure(cond,msg):
    if not cond:
        raise ValueError(msg)

def digest(path):
    h = sha256()
    with path.open('rb') as fp:
        for data in iter(lambda:fp.read(1<<20),b''):
            h.update(data)
    return h.hexdigest()

def inventory():
    names = [PROJECT/'lean-toolchain',PROJECT/'lake-manifest.json']
    names += [PROJECT/'Certificate'/(s+'.lean') for s in CHECKER]
    names += [SRC/s for s in TOOLS]
    return {str(f.relative_to(PROJECT)):digest(f) for f in names}

def run(cmd,**kw):
    return subprocess.run(cmd,check=True,**kw)

def output(cmd,**kw):
    return subprocess.check_output(cmd,text=True,**kw).strip()

def setup(dest,build):
    os.chdir(PROJECT)
    os.environ['LEAN_ABORT_ON_PANIC'] = '1'
    os.environ.setdefault('LEAN_NUM_THREADS','2')
    if build:
        run(['lake','build','Pessimal'])
    # Make the build environment independent of the current working directory.
    paths = output(['lake','env','printenv','LEAN_PATH']).split(os.pathsep)
    paths = [str(Path(p).resolve()) for p in paths if p]
    os.environ['LEAN_PATH'] = os.pathsep.join([*paths,str(dest)])
    prefix = Path(output(['lean','--print-prefix']))
    os.environ['PATH'] = str(prefix/'bin') + os.pathsep + os.environ['PATH']
    version = output(['lean','--version'])
    say(version)
    say('Proof directory',dest)
    return version

def compile_module(name,threads=1,report=False):
    cmd = ['lean','-j'+str(threads),'-s131072','-DwarningAsError=true',
           '-o',name+'.olean',name+'.lean']
    if not report:
        run(cmd)
        return
    r = subprocess.run(cmd, text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    say(r.stdout.rstrip())
    r.check_returncode()
    (Path('logs')/(Path(name).name+'.log')).write_text(r.stdout)
    return r.stdout

def receipts(text,expected,no_axioms=()):
    found = {}
    for line in text.splitlines():
        m = re.fullmatch(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])",line)
        if not m:
            continue
        nm = m.group(1)
        deps = set(m.group(3).split(', ')) if m.group(3) else set()
        ensure(nm not in found,'duplicate axiom audit for '+nm)
        ensure(deps <= BASE,'unexpected axioms for '+nm+': '+str(deps))
        if nm in no_axioms:
            ensure(not deps,'unexpected dependency in pure proof: '+nm)
        found[nm] = sorted(deps)
    ensure(set(found)==set(expected),'missing or extra axiom reports: '+str(set(found)^set(expected)))
    return found

def build_generator():
    cxx = os.environ.get('CXX','c++')
    flags = [cxx,'-std=c++20','-O3','-ftrapv']
    flags += shlex.split(os.environ.get('CXXFLAGS',''))
    run([*flags,'-DSTREAM',GEN/'proof.cpp','-o','propose'])

def proposal(i,source):
    dest = Path('records')/f'{i}.bin'
    with dest.open('xb') as fp:
        if source is None:
            with (Path('logs')/f'propose-{i}.log').open('wb') as log:
                run(['./propose','880','1447500',str(i),'16'],stdout=fp,stderr=log)
        else:
            choices = [source/f'part-{i:02}.bin.xz', source/f'{i}.bin', source/f'{i}.bin.xz']
            f = next((p for p in choices if p.is_file()), None)
            ensure(f is not None, f'missing transcript part {i} under {source}')
            say('Reading',f)
            with (lzma.open(f,'rb') if f.suffix=='.xz' else f.open('rb')) as inp:
                shutil.copyfileobj(inp,fp,length=1<<20)
    h = digest(dest)
    say(f'Proposed partition {i}, SHA-256 {h}')
    return (dest.name,h)

def partition(args,small):
    count = 1 if small else 16
    if not args.records:
        build_generator()
    Path('records').mkdir()
    ref = {line.split()[1]:line.split()[0] for line in (SRC/'transcript.sha256').read_text().splitlines()}
    order = sorted(range(count),key=lambda i:abs(i-8))
    with ThreadPoolExecutor(max_workers=min(count,args.workers)) as pool:
        raw = dict(pool.map(lambda i:proposal(i,args.records),order))
    differ = [f for f,h in raw.items() if ref.get(f)!=h]
    if differ:
        say('Different search choices from the supplied reference:',differ)
        say('Acceptance still requires checking every root.')
        ensure(not args.exact,'reference transcript mismatch')
    else:
        say('All input digests agree with the reference.')
    (Path('logs')/'transcript.sha256').write_text(''.join(f'{raw[i]}  {i}\n' for i in sorted(raw)))
    run([os.environ.get('CXX','c++'),'-std=c++20','-O3','slices.cpp','-o','slices'])
    cmd = ['./slices','records','42000','4600',str(BATCH)]
    if small:
        cmd.append('octagon')
    with Path('logs/partition.txt').open('w') as log:
        run(cmd,stderr=log)
    say(Path('logs/partition.txt').read_text().strip())
    return raw

def jobs():
    result = {}
    for line in Path('jobs.txt').read_text().splitlines():
        i,root,rows,leaves,n = map(int,line.split())
        ensure(i==len(result) and 0<=root<=16 and n>0,'invalid job table')
        result[i] = (root,rows,leaves,n)
    return result

def exact(manifest):
    """Check reproducibility of the partition, including the unit of parallel work."""
    files = {**manifest['files'], 'jobs.txt':manifest['jobs']}
    text = ''.join(f'{files[name]}  {name}\n' for name in sorted(files))
    actual = sha256(text.encode('utf-8')).hexdigest()
    mode = 'sample' if manifest['sample'] else 'full'
    target = {name:h for h,name in map(str.split,(SRC/'inputs.sha256').read_text().splitlines())}
    ensure(target[mode]==actual,'partition differs from the reference')
    Path('logs/inputs.sha256').write_text(text)
    say('Matched',len(files)-1,'generated sources and data files plus jobs.txt.')
    report = assembly.check(Path('.'))
    Path('logs/assembly.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')

def prepare(args,version,small):
    Path('logs').mkdir()
    for f in [*TOOLS,'Forest.lean','Complete.lean']:
        shutil.copyfile(SRC/f,f)
    compile_module('Emit')
    compile_module('Parallel')
    raw = partition(args,small)
    table = jobs()
    expected = {16} if small else set(range(17))
    ensure({t[0] for t in table.values()} == expected,'incomplete subdivision')
    files = sorted(Path('Data').glob('*.bin')) + sorted(Path('Blocks').glob('*.lean'))
    manifest = {'source': inventory(), 'version': version,'sample': small,
                'jobs': digest(Path('jobs.txt')),'records':raw,
                'files': {str(f):digest(f) for f in files}}
    if args.exact:
        exact(manifest)
    Path('prepared.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    say('Prepared',len(table),'blocks. No large coverage result has yet been checked.')

def verify_setup(version,allow_sample=False):
    m = json.loads(Path('prepared.json').read_text())
    # The Linux and macOS builds have different platform strings.
    commit = lambda v: re.search(r'commit ([a-f0-9]+)',v).group(1)
    ensure(commit(version)==commit(m['version']),'different Lean revision')
    ensure(allow_sample or not m['sample'],'expected a full-size prepared workspace')
    ensure(m['source']==inventory(),'input sources have changed since preparation')
    ensure(m['jobs']==digest(Path('jobs.txt')),'job table has changed')
    for f in TOOLS:
        ensure(digest(Path(f))==digest(SRC/f),'wrong local copy: '+f)
    return m

def ready(i):
    b = f'B{i}'
    ok = Path('logs')/(b+'.ok')
    return (ok.is_file() and ok.read_text().startswith(b+' checked') and
            all((Path('Blocks')/(b+'.'+ext)).stat().st_size>0 if
                (Path('Blocks')/(b+'.'+ext)).is_file() else False for ext in MOD_PARTS))

def only(args,table):
    ids = sorted(table,key=lambda i:-(table[i][1]+table[i][2]))
    if args.shard:
        k,n = map(int,args.shard.split('/'))
        ensure(0 <= k < n <= len(ids),'shards are numbered from 0 to n-1')
        ids = ids[k::n]
    if args.blocks:
        ids = list(map(int,args.blocks.split(',')))
        ensure(ids and len(set(ids))==len(ids) and set(ids)<=set(table),'invalid block numbers')
    return ids

def check_file(manifest,f):
    ensure(manifest['files'][str(f)]==digest(Path(f)),'modified input: '+str(f))

def blocks(args,manifest):
    table = jobs()
    ids = only(args,table)
    todo = []
    for i in ids:
        check_file(manifest, f'Data/B{i}.bin')
        if not ready(i):
            todo.append(i)
    say('Selected',len(ids),'blocks. To check now:',len(todo))
    if todo:
        # No two workers write to the same module. Each queue starts with
        # its largest task. Each task uses an independent initial environment.
        n = min(args.workers,len(todo))
        work = [todo[k::n] for k in range(n)]
        body = Path('Threads.in').read_text().replace('@BATCHES@',str(work))
        body = body.replace('@DIRECTORY@','"."').replace('@LIMIT@',str(BATCH))
        tmp = Path('Run'+str(os.getpid())+'_'+str(todo[0])+'.lean')
        tmp.write_text(body)
        run(['lean','-j1','-s131072','-DwarningAsError=true',tmp])
    ensure(all(ready(i) for i in ids),'incomplete proof outputs')
    say('All',len(ids),'selected block modules are present.')

def inspect(args,manifest):
    ids = only(args,jobs())
    for i in ids:
        check_file(manifest, f'Data/B{i}.bin')
        ensure(ready(i),'missing proof for B'+str(i))
    cmd = [sys.executable,'-B',SRC/'scan.py','-j',str(args.workers)]
    if args.shard or args.blocks:
        cmd.extend(['--blocks',','.join(map(str,ids))])
    dest = Path('logs')/('scan.txt' if not (args.shard or args.blocks) else f'scan-{ids[0]}.txt')
    with dest.with_suffix('.tmp').open('w') as fp:
        run(cmd,stdout=fp)
    dest.with_suffix('.tmp').replace(dest)

def inspect_ranges(table,roots):
    # Upper trees must use each and every piece, once, in stream order.
    index={}
    pos=0
    for r,_,_,n in table.values():
        first,count=index.setdefault(r,(pos,0))
        ensure(first+count==pos,'pieces out of order in range '+str(r))
        index[r]=(first,count+n)
        pos+=n
    specs=[]
    want=[]
    for r in roots:
        first,n=index[r]
        specs.append(f'{r}:{first}:{n}')
        want.append(f'R{r} first={first} pieces={n} proofs={max(1,n-1)}')
    cmd=['lean','-j1','-s131072','-DwarningAsError=true','--run',
         SRC/'Scan.lean','.','.',*specs]
    report=output(cmd)
    ensure(report.splitlines()==want,'unexpected upper tree counts')
    say(report)
    for r,line in zip(roots,want):
        Path(f'logs/upper-{r}.txt').write_text(line+'\n')

def combine(args,manifest,small=False):
    table = jobs()
    roots = [16] if small else list(range(17))
    if args.roots:
        roots = list(map(int,args.roots.split(',')))
        ensure(roots and set(roots)<=set(range(17)) and len(set(roots))==len(roots),'invalid range selection')
    missing = [i for i,r in table.items() if r[0] in roots and not ready(i)]
    ensure(not missing,f'{len(missing)} incomplete blocks, first few {missing[:12]}')
    results = {}
    for r in roots:
        name = f'Blocks/R{r}'
        check_file(manifest, name+'.lean')
        check_file(manifest, f'Data/R{r}.bin')
        target = f'closedRange{r}'
        log = compile_module(name,report=True)
        results.update(receipts(log,[target],[target]))
    inspect_ranges(table,roots)
    if small:
        say('Sample passed. This checks the eight-point range only.')
        return
    if set(roots) != set(range(17)):
        say('Checked only the selected ranges. Run merge without --roots for the final proof.')
        return
    for f in ['Forest.lean','Complete.lean']:
        shutil.copyfile(SRC/f,f)
    proof = 'Pessimal.Cert.verified'
    log = compile_module('Forest',report=True)
    results.update(receipts(log,[proof],[proof]))
    expected = [s.split()[-1] for s in Path('Complete.lean').read_text().splitlines()
                if s.startswith('#print axioms ')]
    log = compile_module('Complete',threads=2,report=True)
    results.update(receipts(log,expected,[proof]))
    Path('logs/axioms.json').write_text(json.dumps(results,indent=2,sort_keys=True)+'\n')
    say('PASS. Both theorems, the local corollary and the strict bound on the infimum have been checked.')
    say('Use the same project and proof directory to import Complete.')

def parse():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('workers',nargs='?',type=int,default=2,help='parallel kernel workers')
    p.add_argument('--phase',choices=['all','sample','prepare','blocks','inspect','merge','status'],
                   default='all')
    p.add_argument('--work',type=Path,help='new directory for all, sample or prepare, existing one otherwise')
    p.add_argument('--records',type=Path,help='read part-00.bin.xz through part-15.bin.xz (or 0.bin through 15.bin) instead of running the search')
    p.add_argument('--exact',action='store_true',help='also demand byte agreement with the reference inputs')
    select=p.add_mutually_exclusive_group()
    select.add_argument('--shard',help='zero-based shard k/n, for blocks or inspect')
    select.add_argument('--blocks',help='explicit comma-separated block IDs, for blocks or inspect')
    p.add_argument('--roots',help='explicit comma-separated range IDs, for partial merge')
    args=p.parse_args()
    if args.workers < 1:
        p.error('the number of workers must be positive')
    if args.phase not in ('blocks','inspect') and (args.shard or args.blocks):
        p.error('use block selection with blocks or inspect')
    if args.phase != 'merge' and args.roots:
        p.error('use range selection with merge')
    fresh = args.phase in ('prepare','sample','all')
    if not fresh and (args.records or args.exact):
        p.error('use --records or --exact at preparation only')
    if args.records:
        args.records = args.records.resolve(strict=True)
    if args.work:
        args.work = args.work.resolve()
        if fresh:
            args.work.mkdir(parents=True,exist_ok=False)
        elif not args.work.is_dir():
            p.error('supply an existing proof directory')
    elif fresh:
        args.work = Path(tempfile.mkdtemp(dir=PROJECT,prefix='.proof-'))
    else:
        p.error('supply --work for an existing proof')
    return args

def main():
    args = parse()
    phase = args.phase
    start = time.monotonic()
    small = phase=='sample'
    fresh = phase in ('prepare','all','sample')
    if phase=='status':
        os.chdir(args.work)
        table = jobs()
        done = {i for i in table if ready(i)}
        say(len(done),'of',len(table),'blocks ready,',sum(table[i][1] for i in done),'rows.')
        say('Complete range inputs:',sorted({x[0] for x in table.values()} -
            {v[0] for i,v in table.items() if i not in done}))
        return
    version = setup(args.work,fresh or phase=='merge')
    os.chdir(args.work)
    if fresh:
        prepare(args,version,small)
        manifest = json.loads(Path('prepared.json').read_text())
    else:
        manifest = verify_setup(version)
    if phase in ('blocks','all','sample'):
        blocks(args,manifest)
    if phase in ('inspect','all','sample'):
        inspect(args,manifest)
    if phase in ('merge','all','sample'):
        combine(args,manifest,small)
    say('Finished',phase,'in',round(time.monotonic()-start,1),'seconds in',args.work)

if __name__ == '__main__':
    main()
