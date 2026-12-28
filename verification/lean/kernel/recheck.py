"""Optional kernel replays or proof exports from a completed build.

Use modules for a second kernel check of block declarations and joins
for the upper trees and final theorems. Use blocks, ranges or full for
exports. Run in verification/lean. Pass --work the proof directory created by
kernel-check.sh. Large exports go into WORK/exports. Use --reuse only
when the existing export is the file you want the checker to read.
Use --hashes FILE to compare selected exports with recorded SHA-256 hashes.
"""
import argparse
import json
import os
import re
from pathlib import Path
import sys
import tempfile

import run as build

sys.path.insert(0,str(build.PROJECT))
from inspect_export import FULL, inspect

CHECKERS = ('leanchecker','leanchecker-paranoid','nanoda','lean4lean','con-ron','con-leche')

def read_hashes(path):
    result = {}
    for line in path.read_text().splitlines():
        entry = re.fullmatch(r'([0-9a-f]{64})  ([A-Za-z0-9.]+\.ndjson)',line)
        build.ensure(entry is not None,'invalid digest record '+line)
        key = entry[2]
        build.ensure(key not in result,'duplicate digest record for '+key)
        result[key]=entry[1]
    build.ensure(result,'empty digest list')
    return result

def check(program,path,n,example,pure):
    if program is None:
        return
    print('Checking',path,'with',program,flush=True)
    if program in ('leanchecker','leanchecker-paranoid'):
        build.run([program,'--from-export',path])
    elif program == 'lean4lean':
        build.run([program,'--import',path])
    elif program == 'nanoda':
        spec = json.loads((build.PROJECT/'nanoda.json').read_text())
        spec.update(pp_declars=[example],num_threads=n)
        if pure:
            spec.update(permitted_axioms=[],pp_declars=[])
        with tempfile.TemporaryDirectory() as tmp:
            cfg = Path(tmp)/'check.json'
            cfg.write_text(json.dumps(spec))
            with path.open('rb') as fp:
                build.run(['nanoda_bin',cfg],stdin=fp)
    else:
        build.run([program,'--jobs='+str(n),'--verified','--progress=60s',path])

def export(args,module,targets,pieces,pure):
    path = Path('exports')/(module+'.ndjson')
    if args.reuse:
        build.ensure(path.is_file(),'missing export '+str(path))
    else:
        build.ensure(not path.exists(),'file exists, use --reuse or move '+str(path))
        print('Exporting',module,'with',sum(k.startswith('boundaryBox') for k in set(targets)|pieces),'pieces',flush=True)
        tmp = path.with_suffix('.tmp')
        with tmp.open('wb') as fp:
            build.run(['leanexport',module,'--',*targets],stdout=fp)
        tmp.replace(path)
    print(path,path.stat().st_size,'bytes',flush=True)
    inspect(path,set(targets)|pieces,[],not pure,pure)
    if args.hashes:
        build.ensure(path.name in args.hashes,'no recorded hash for '+path.name)
        build.ensure(build.digest(path)==args.hashes[path.name],'hash mismatch for '+path.name)
        print('Matched recorded export:',path.name,flush=True)
    for tool in CHECKERS if args.checker=='all' else [args.checker]:
        check(tool,path,args.jobs,targets[0],pure)
    if args.discard:
        path.unlink()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['modules','joins','blocks','ranges','full'])
    p.add_argument('--work',required=True,type=Path)
    p.add_argument('--jobs','-j',type=int,default=2)
    p.add_argument('--checker',choices=(*CHECKERS,'all'),help='also check exported proof terms')
    p.add_argument('--hashes',type=Path,help='require matching SHA-256 hashes for the selected exports')
    p.add_argument('--roots',help='restrict joins or ranges to these roots, e.g. 0,15,16')
    choice=p.add_mutually_exclusive_group()
    choice.add_argument('--blocks',help='explicit list of block numbers, e.g. 0,5')
    choice.add_argument('--shard',help='select every nth block, as in kernel-check.sh')
    out=p.add_mutually_exclusive_group()
    out.add_argument('--reuse',action='store_true',help='use existing exports')
    out.add_argument('--discard',action='store_true',help='discard a new export after successful checking')
    args=p.parse_args()
    if args.jobs<=0:
        p.error('number of jobs must be positive')
    if args.roots and args.mode not in ('ranges','joins'):
        p.error('use --roots with ranges or joins')
    if (args.blocks or args.shard) and args.mode not in ('blocks','modules'):
        p.error('use block selection with modules or blocks')
    if args.discard and not (args.checker or args.hashes):
        p.error('choose a checker or supply hashes before discarding exports')
    if args.hashes:
        if args.mode in ('modules','joins'):
            p.error('use --hashes with an export mode')
        args.hashes=read_hashes(args.hashes)
    if args.mode in ('modules','joins') and (args.checker or args.reuse):
        p.error('modules and joins use leanchecker directly')
    wd = args.work.resolve(strict=True)
    os.environ['LEAN_NUM_THREADS']=str(args.jobs)
    version=build.setup(wd,False)
    os.chdir(wd)
    limited = args.mode in ('blocks','modules') or args.roots=='16'
    manifest=build.verify_setup(version,allow_sample=limited)
    if manifest['sample']:
        print('Checking only the eight-point sample.')
    table=build.jobs()
    roots = list(range(17)) if not args.roots else list(map(int,args.roots.split(',')))
    build.ensure(roots and set(roots)<=set(range(17)) and len(set(roots))==len(roots),'invalid roots')
    if args.mode=='modules':
        ids = build.only(args,table)
        build.ensure(all(build.ready(i) for i in ids),'missing one or more modules')
        # Limit simultaneous imports, especially on clusters with low file limits.
        for k in range(0,len(ids),64):
            names = ['Blocks.B'+str(i) for i in ids[k:k+64]]
            build.run(['leanchecker','--verbose',*names])
            print('Replayed',k+len(names),'of',len(ids),'block modules.',flush=True)
        print('PASS. Replayed all selected block modules.')
        return
    if args.mode=='joins':
        names=['Blocks.R'+str(i) for i in roots]
        if not args.roots:
            names+=['Forest','Complete']
        build.run(['leanchecker','--verbose',*names])
        print('PASS. Replayed',len(names),'joining module.' if len(names)==1 else 'joining modules.')
        return
    Path('exports').mkdir(exist_ok=True)
    pieces={}
    first=0
    for i,(_,_,_,n) in table.items():
        pieces[i]=['boundaryBox'+str(j) for j in range(first,first+n)]
        first+=n
    if args.mode=='blocks':
        for i in build.only(args,table):
            export(args,'Blocks.B'+str(i),pieces[i],set(),True)
    elif args.mode=='ranges':
        for r in roots:
            wanted={s for i,row in table.items() if row[0]==r for s in pieces[i]}
            export(args,'Blocks.R'+str(r),['closedRange'+str(r)],wanted,True)
    else:
        all_pieces={s for group in pieces.values() for s in group}
        all_pieces.update('closedRange'+str(i) for i in range(17))
        export(args,'Complete',FULL,all_pieces,False)
    print('PASS. Export inspection completed'+
          (' and '+('all six checkers' if args.checker=='all' else args.checker)+
           ' accepted every selected export.' if args.checker else '.'))

if __name__=='__main__':
    main()
