"""Recover the uncompressed streams from the pieces used by Lean.

This is an independent check of slices.cpp and of the input counts.
It verifies the seven-axis paths, split tags, row boundaries, original
bytes and file endings. It does not evaluate a single inequality.
Run on a full or sample directory produced by kernel-check.sh.
"""
import argparse
from collections import Counter
import json
import mmap
from pathlib import Path
from struct import unpack_from

def require(condition, msg):
    if not condition:
        raise ValueError(msg)

def tree(data, start, counts):
    """Skip exactly one subtree. Each split creates one additional child."""
    p = start
    todo = 1
    splits = empty = leaves = rows = single = 0
    while todo:
        tag = data[p]
        p += 1
        if 1 <= tag <= 7:
            todo += 1
            splits += 1
            continue
        todo -= 1
        if tag == 0:
            empty += 1
            continue
        if tag > 19:
            raise ValueError('unknown tag in subtree')
        leaves += 1
        rows += tag - 7
        for _ in range(tag-7):
            mode = data[p]
            if mode == 2:
                p += 6
                single += 1
            elif mode <= 1:
                p += 33
            else:
                raise ValueError('unknown row type')
    require(p <= len(data) and splits+1 == empty+leaves, 'incomplete subtree')
    counts.update(splits=splits, geometric=empty, weighted=leaves, rows=rows, single=single)
    return p

def outline(mapping, pos=0, path=b''):
    axis = mapping[pos]
    if axis == 0:
        yield (path,unpack_from('<I',mapping,pos+1)[0])
        return pos+5
    require(axis <= 7 and len(path) < 151, 'invalid cut in upper tree')
    yield axis
    mid = yield from outline(mapping,pos+1,path+bytes([axis-1]))
    return (yield from outline(mapping,mid,path+bytes([axis+7])))

def compare(work, root, raw, begin, pieces):
    mapping = (work/'Data'/f'R{root}.bin').read_bytes()
    branch = outline(mapping)
    counts = Counter()
    p = begin
    for block,first,n,rows,leaves in pieces:
        data = (work/'Data'/f'B{block}.bin').read_bytes()
        q = 0
        c = Counter()
        for i in range(first,first+n):
            item = next(branch)
            while isinstance(item,int):
                require(raw[p] == item,'split differs from original')
                counts['splits'] += 1
                p += 1
                item = next(branch)
            path,idx = item
            j,r,h = unpack_from('<IBB',data,q)
            q += 6
            require(i == j == idx and r == root and h == len(path) and
                    path == data[q:q+h],f'incorrect piece or path at {i}')
            q += h
            end = tree(data,q,c)
            stop = p + end - q
            require(data[q:end] == raw[p:stop],f'piece {i} differs from original')
            q,p = end,stop
        require(q == len(data) and c['rows'] == rows and c['weighted']+c['geometric'] == leaves,
                f'count or length mismatch, block {block}')
        counts.update(c)
        counts.update(pieces=n,blocks=1)
    try:
        next(branch)
    except StopIteration as done:
        require(done.value == len(mapping),'unused suffix on upper tree')
    else:
        raise ValueError('excess upper tree')
    require(counts['weighted']+counts['geometric'] == counts['splits']+1,
            'counts inconsistent at root')
    return p,counts

def check(work):
    groups = {}
    first = 0
    for j,line in enumerate((work/'jobs.txt').read_text().splitlines()):
        i,r,rows,leaves,n = map(int,line.split())
        require(j == i and n > 0,'job table')
        groups.setdefault(r,[]).append((i,first,n,rows,leaves))
        first += n
    sample = set(groups)=={16}
    require(sample or set(groups)==set(range(17)),'missing ranges')
    summary = {}
    total = Counter()
    common = None
    repeat = Counter()
    for i in range(1 if sample else 16):
        with (work/'records'/f'{i}.bin').open('rb') as fp, mmap.mmap(
                fp.fileno(),0,access=mmap.ACCESS_READ) as raw:
            if i == 0:
                p,c = compare(work,16,raw,0,groups[16])
                total.update(c)
                summary[16] = dict(c)
                common = raw[:p]
                if sample:
                    break
            else:
                p = tree(raw,0,repeat)
                require(raw[:p]==common,'the repeated eight-point input differs')
            q,c = compare(work,i,raw,p,groups[i])
            require(q == len(raw),'unused suffix in original')
            total.update(c)
            summary[i] = dict(c)
            print('Matched both trees of part',i,flush=True)
    total['nodes'] = total['splits'] + total['geometric'] + total['weighted']
    total['roots'] = len(groups)
    repeat['nodes'] = repeat['splits'] + repeat['geometric'] + repeat['weighted']
    repeat['roots'] = 0 if sample else 15
    print('Lean inputs:',dict(total))
    print('Repeated eight-point inputs omitted:',dict(repeat))
    return dict(lean=dict(total),repeats=dict(repeat),ranges=summary)

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--report',type=Path)
    opts=p.parse_args()
    result=check(opts.work)
    if opts.report:
        opts.report.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
