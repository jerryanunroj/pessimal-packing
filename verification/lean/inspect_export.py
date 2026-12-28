#!/usr/bin/env python3
"""Inspect a Lean export, including the actual binders of selected statements.

This is a dependency and statement audit. The kernel and the independent
checkers verify the proofs. Names x0, x1, ... are assigned by binder depth.
Term arguments are shown explicitly, universe arguments on constants are
omitted, and Sort@k denotes universe level ID k in the export.
"""
from array import array
from contextlib import contextmanager
import argparse
from functools import lru_cache
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
STANDARD = {'propext','Quot.sound','Classical.choice'}
FULL = ['Pessimal.Seven.regular_heptagon_all','Pessimal.Seven.local_corollary_all',
        'Pessimal.Cert.verified'] + ['Pessimal.Certified.'+s for s in (
        'finite_coverage','area_bound','universal_bound','packing_limit',
        'density_bound','strict_infimum','gap','theorem_two','interval','paper')]

@contextmanager
def proof_stream(path):
    if path.suffix=='.zst':
        with subprocess.Popen(['zstd','-qdc','--',path],stdout=subprocess.PIPE) as p:
            try:
                yield p.stdout
            finally:
                p.stdout.close()
            if p.wait()!=0:
                raise ValueError('zstd could not read the complete proof')
    else:
        with (lzma.open if path.suffix=='.xz' else open)(path,'rb') as fp:
            yield fp

def inspect(path,targets,show,full,pure=False):
    if show and full:
        # The optional large export can contain hundreds of millions of
        # expressions. Keep only a sparse index and small cache in memory.
        with tempfile.TemporaryFile() as spool:
            return parse(path,targets,show,full,pure,spool)
    return parse(path,targets,show,full,pure,None)

def parse(path,targets,show,full,pure,spool):
    names = {0:''}
    declarations = {}
    axioms = set()
    proofs = set()
    h = sha256()
    data = bytearray()
    offsets = array('Q')
    count = 0
    expr = re.compile(rb'"ie":(\d+)')
    group = 512
    num_expr = 0
    with proof_stream(path) as fp:
        for line in fp:
            h.update(line)
            if show:
                m = expr.search(line)
                if m:
                    if int(m[1])!=num_expr:
                        raise ValueError('expression index mismatch')
                    if spool is None:
                        offsets.append(len(data))
                        data.extend(line)
                    else:
                        if num_expr%group==0: offsets.append(spool.tell())
                        spool.write(line)
                    num_expr+=1
                    continue
            if not line.startswith((b'{"in":',b'{"def":',b'{"thm":',b'{"axiom":',b'{"meta":',b'{"inductive":')):
                continue
            row = json.loads(line)
            if 'in' in row:
                s = row.get('str',row.get('num'))
                root = s['pre']
                names[row['in']] = (names[root]+'.' if root else '')+str(s.get('str',s.get('i')))
            elif 'meta' in row:
                print('Lean',row['meta']['lean'])
            elif 'inductive' in row and show:
                for tag in ('types','ctors'):
                    for info in row['inductive'][tag]:
                        n = names[info['name']]
                        if n in show:
                            declarations[n] = (tag,info)
                        if tag=='ctors' and names[info['induct']] in show:
                            key = names[info['induct']]
                            declarations[key][1].setdefault('constructors',[]).append((n,info))
            else:
                for k in ('def','thm','axiom'):
                    if k not in row:
                        continue
                    n = names[row[k]['name']]
                    if k=='axiom': axioms.add(n)
                    if k=='thm':
                        if n in targets: proofs.add(n)
                        if re.fullmatch(r'boundaryBox\d+',n): count+=1
                    if n in show: declarations[n] = (k,row[k])
    absent = targets-proofs
    print('SHA-256 of uncompressed export',h.hexdigest())
    print('Axioms',sorted(axioms))
    if axioms!=(set() if pure else STANDARD):
        raise ValueError('unexpected axiom set')
    if absent:
        raise ValueError('missing theorems '+str(sorted(absent)[:20]))
    print('Found',len(targets),'required theorems.')
    if full:
        if not count: raise ValueError('no proof pieces in final export')
        expected=sum(bool(re.fullmatch(r'boundaryBox\d+',n)) for n in targets)
        if expected and count!=expected: raise ValueError('unexpected number of proof pieces')
        print('Proof pieces in final export',count)

    if spool is not None: offsets.append(spool.tell())

    @lru_cache(maxsize=256)
    def chunk(k):
        spool.seek(offsets[k])
        return spool.read(offsets[k+1]-offsets[k]).splitlines()

    @lru_cache(maxsize=16384)
    def node(i):
        if spool is None:
            start = offsets[i]
            obj = json.loads(data[start:data.index(b'\n',start)])
        else:
            obj = json.loads(chunk(i//group)[i%group])
        if obj['ie']!=i: raise ValueError('bad expression ID')
        return obj

    def term(i,d=0):
        e = node(i)
        if 'bvar' in e:
            if not 0<=e['bvar']<d: raise ValueError('loose bound variable')
            return 'x'+str(d-e['bvar']-1)
        if 'const' in e: return names[e['const']['name']]
        if 'natVal' in e: return str(e['natVal'])
        if 'strVal' in e: return json.dumps(e['strVal'])
        if 'sort' in e: return 'Sort@'+str(e['sort'])
        if 'app' in e:
            args=[]
            while 'app' in e:
                args.append(term(e['app']['arg'],d))
                i=e['app']['fn']
                e=node(i)
            return '('+' '.join([term(i,d),*reversed(args)])+')'
        for key in ('lam','forallE','letE'):
            if key in e:
                a=e[key]
                fields=[key,'x'+str(d),term(a['type'],d)]
                if key=='letE': fields.append(term(a['value'],d))
                fields.append(term(a['body'],d+1))
                return '('+' '.join(fields)+')'
        if 'proj' in e:
            a=e['proj']
            return f"(proj {names[a['typeName']]} {a['idx']} {term(a['struct'],d)})"
        raise ValueError('unsupported expression '+str(e))

    for n in show:
        if n not in declarations: raise ValueError('unknown theorem, definition or type '+n)
        k,info = declarations[n]
        print('\n'+k,n)
        print(term(info['type']))
        if k=='def': print(term(info['value']))
        for c,ctor in info.get('constructors',[]):
            print(c,term(ctor['type']))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('path',type=Path,nargs='?',default=HERE/'exports/pessimal.ndjson.xz')
    p.add_argument('--full',action='store_true',help='expect the complete large proof')
    p.add_argument('--pieces',type=int,help='require exactly this many consecutive boundaryBox proofs with --full')
    p.add_argument('--show',nargs='+',default=[],help='also decode theorem types or definitions (with --full allow temporary disk space for the uncompressed expressions)')
    p.add_argument('--targets',type=Path,default=HERE/'targets.txt')
    p.add_argument('--pure',action='store_true',help='require an axiom-free export (provide --targets)')
    args=p.parse_args()
    if args.pure and args.full: p.error('--pure and --full are mutually exclusive')
    required=set(FULL + [f'closedRange{i}' for i in range(17)] if args.full
                 else args.targets.read_text().splitlines())
    if args.pieces is not None:
        if not args.full or args.pieces<1: p.error('use --pieces with --full and a positive count')
        required.update(f'boundaryBox{i}' for i in range(args.pieces))
    if not required: p.error('empty theorem list')
    inspect(args.path,required,args.show,args.full,args.pure)
