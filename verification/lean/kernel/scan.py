"""Match public signatures and all private terms against the original trees.
This optional read-back supplements kernel checking and requires the same
Lean toolchain. No external Python dependencies are used.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys

LINE = re.compile(r'B(\d+) first=(\d+) pieces=(\d+) rows=(\d+) proofs=(\d+)')

def index(base):
    first = 0
    mapping = {}
    for line in (base/'jobs.txt').read_text().splitlines():
        i, root, rows, leaves, n = map(int,line.split())
        if i != len(mapping) or n < 1:
            raise ValueError('invalid block sequence')
        mapping[i] = (first,n,rows)
        first += n
    return mapping

def extract(text, mapping):
    seen = {}
    for line in text.splitlines():
        m = LINE.fullmatch(line)
        if not m:
            raise ValueError('unexpected scan result: '+line)
        i, x, n, r, c = map(int,m.groups())
        if i in seen or mapping[i] != (x,n,r) or c < n or (c-n)%2:
            raise ValueError('inconsistent block summary: '+line)
        seen[i] = (n,r,c)
    return seen

def run(opts):
    mapping = index(opts.data)
    if opts.ready:
        ids = [i for i in mapping if (opts.modules/'logs'/f'B{i}.ok').is_file()]
    else:
        ids = list(mapping)
    if opts.blocks:
        ids = [int(i) for i in opts.blocks.split(',')]
    if not ids or len(ids)!=len(set(ids)) or not set(ids).issubset(mapping):
        raise ValueError('no blocks or invalid block selection')
    batch = opts.batch
    todo = [ids[i:i+batch] for i in range(0,len(ids),batch)]
    src = Path(__file__).resolve().with_name('Scan.lean')
    env = os.environ.copy()
    env.update(LEAN_NUM_THREADS='1', LEAN_ABORT_ON_PANIC='1')
    def scan(blocks):
        cmd = [opts.lean,'-j1','-s131072','--run',src,opts.modules,opts.data,*map(str,blocks)]
        r = subprocess.run(cmd,env=env,text=True,stdout=subprocess.PIPE)
        if r.returncode:
            print(r.stdout,file=sys.stderr)
            r.check_returncode()
        if set(extract(r.stdout,mapping)) != set(blocks):
            raise ValueError('incomplete scan')
        return r.stdout
    totals = [0,0,0]
    count = 0
    with ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        for result in pool.map(scan,todo):
            for block,row in extract(result,mapping).items():
                count += 1
                for j, value in enumerate(row):
                    totals[j] += value
            print(result,end='',flush=True)
            print('Inspected',count,'of',len(ids),'blocks',file=sys.stderr,flush=True)
    print('Scanned',count,'blocks,',totals[0],'pieces,',totals[1],'rows,',
          totals[2],'proofs',file=sys.stderr,flush=True)

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--modules',type=Path,default=Path('.'))
    p.add_argument('--data',type=Path,default=Path('.'))
    p.add_argument('--lean',default='lean')
    p.add_argument('--batch',type=int,default=64)
    p.add_argument('-j','--jobs',type=int,default=1)
    p.add_argument('--blocks',help='comma-separated list of block numbers')
    p.add_argument('--ready',action='store_true',help='only completed blocks')
    args=p.parse_args()
    if min(args.jobs,args.batch)<1:
        p.error('batch size and jobs must be positive')
    run(args)
