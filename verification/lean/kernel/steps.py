"""Recheck the implications from the individual pieces to the final results.

Each leaf of the dependency graph should already have been verified by a
block check. This command abstracts the incoming proof references at each
later step, checks the individual implications in Lean, and optionally
passes their export to another checker. This does not check the blocks.
"""
from collections import Counter
from contextlib import nullcontext
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import re
import run as build
from recheck import CHECKERS, FULL, check, inspect

def plan(table,roots,full):
    ids = {k:[] for k in roots}
    first = 0
    lines = []
    for i,(k,_,_,n) in table.items():
        if k in ids:
            build.ensure(build.ready(i),'missing block '+str(i))
            lines.append(f'block {i} {first} {n}')
            ids[k].extend('boundaryBox'+str(j) for j in range(first,first+n))
        first+=n
    for k,v in ids.items():
        build.ensure(v,'empty range '+str(k))
        lines.append(f'step Blocks/R{k} {max(len(v)-1,1)}')
    if full:
        lines+=['step Forest 1','step Complete '+str(len(FULL)-3)]
    return lines,ids

def dependencies(path,ids,full):
    rows=[line.split() for line in path.read_text().splitlines()]
    targets={}
    used=Counter()
    for k,parts in ids.items():
        for n in parts:
            targets[n]=k
    steps={}
    roots={f'closedRange{k}' for k in ids}
    last=set(FULL[2:]) if full else set()
    for i,(dst,name,*deps) in enumerate(rows):
        build.ensure(dst=='JoinChecks.step'+str(i) and name not in targets,
                     'unexpected or duplicate step '+dst)
        build.ensure(all(d in targets for d in deps),'forward reference at '+name)
        steps[name]=dst
        if name in last:
            if name==FULL[2]:
                build.ensure(set(deps)==roots,'not all roots reach Forest')
            else:
                build.ensure(deps and set(deps)<=last,'missing final premise')
            targets[name]=None
        else:
            m=re.fullmatch(r'(?:_private\.Blocks\.R[0-9]+\.0\.)?closedRange([0-9]+)(?:\.d[0-9]+)?',name)
            build.ensure(m and int(m[1]) in ids,'unexpected range step '+name)
            k=int(m[1])
            build.ensure(len(deps)==min(2,len(ids[k])) and all(targets[d]==k for d in deps),
                         'bad range inputs at '+name)
            targets[name]=k
        used.update(deps)
    build.ensure(roots | last <= set(steps),'missing conclusions')
    for name,k in targets.items():
        if k is not None:
            build.ensure(used[name]==(1 if full or name not in roots else 0),
                         'wrong number of references to '+name)
    return steps

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',required=True,type=Path)
    p.add_argument('--roots',help='only recheck selected ranges, e.g. 1,16')
    p.add_argument('--out',type=Path,help='keep the plan, graph and export in this new directory')
    p.add_argument('--checker',choices=(*CHECKERS,'all'),help='also check the exported implications')
    p.add_argument('-j','--jobs',type=int,default=2)
    args=p.parse_args()
    wd=args.work.resolve(strict=True)
    roots=list(range(17)) if args.roots is None else list(map(int,args.roots.split(',')))
    if not roots or len(set(roots))!=len(roots) or not set(roots)<=set(range(17)):
        p.error('invalid range selection')
    if args.jobs<1:
        p.error('number of workers must be positive')
    full=args.roots is None
    folder=args.out.resolve() if args.out else None
    version=build.setup(wd,False)
    os.chdir(wd)
    manifest=build.verify_setup(version,allow_sample=(roots==[16]))
    if manifest['sample']:
        print('Checking only the eight-point sample.')
    lines,ids=plan(build.jobs(),roots,full)
    if folder:
        folder.mkdir()
    with (nullcontext(folder) if folder else TemporaryDirectory()) as raw:
        out=Path(raw)
        (out/'steps.plan').write_text(''.join(l+'\n' for l in lines))
        env=dict(os.environ,PESSIMAL_STEPS=str(out))
        build.run(['lean','-j1','-s131072','-DwarningAsError=true',build.SRC/'Steps.lean'],env=env)
        steps=dependencies(out/'steps.map',ids,full)
        proof=out/'steps.ndjson'
        inspect(proof,set(steps.values()),[],False,not full)
        example=steps[FULL[-1]] if full else steps['closedRange'+str(roots[0])]
        for tool in CHECKERS if args.checker=='all' else [args.checker]:
            check(tool,proof,args.jobs,example,not full)
        print('PASS. Joining implications:',len(steps), 'Input pieces:',sum(map(len,ids.values())))
        if folder:
            print('Output directory',folder)

if __name__=='__main__':
    main()
