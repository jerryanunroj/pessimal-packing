"""Test that both the term builder and the synchronous Lean kernel reject
false coverage claims. Uses an existing sample or full proof directory.
Works in fresh temporary directories and never edits the real tree.
"""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
import run as build

def zero_weights(blob):
    # The small tree has a single piece, stored after a six-byte header.
    data=bytearray(blob)
    p=6
    changed=0
    while p<len(data):
        tag=data[p]
        p+=1
        if tag>=8:
            for _ in range(tag-7):
                data[p+2:p+6]=bytes(4)
                changed+=1
                p+=6 if data[p]==2 else 33
    build.ensure(p==len(data) and changed>0,'unable to find weights')
    return bytes(data)

def test(name,source,data,passed):
    with tempfile.TemporaryDirectory() as where:
        folder=Path(where)
        for part in ('Data','Blocks','logs'):
            (folder/part).mkdir()
        (folder/'Data/B0.bin').write_bytes(data)
        (folder/'Run.lean').write_text(source)
        res=subprocess.run(['lean','-j1','-s131072','-DwarningAsError=true','Run.lean'],
                           cwd=folder,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        ok=(folder/'logs/B0.ok').is_file()
        mod=(folder/'Blocks/B0.olean.private').is_file()
        if passed:
            build.ensure(res.returncode==0 and ok and mod,res.stdout)
            print('PASS control tree accepted')
        else:
            build.ensure(res.returncode==1 and not ok and not mod,res.stdout)
            build.ensure('kernel' in res.stdout.lower() and 'mismatch' in res.stdout.lower(),res.stdout)
            print('PASS kernel rejected',name)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,required=True)
    args=p.parse_args()
    wd=args.work.resolve(strict=True)
    build.setup(wd,False)
    raw=(wd/'Data/B0.bin').read_bytes()
    build.ensure(raw[:6]==bytes([0,0,0,0,16,0]),'need a single eight-point tree in B0')
    source=(wd/'Threads.in').read_text()
    source=source.replace('@BATCHES@','[[0]]').replace('@DIRECTORY@','"."').replace('@LIMIT@',str(build.BATCH))
    test('control',source,raw,True)
    test('false exclusion of the eight-point root',source,raw[:6]+bytes(1),False)
    test('false exclusion of a twelve-point root',source,bytes(7),False)
    test('all weights zero',source,zero_weights(raw),False)
    test('a tree used at the wrong root',source,bytes(6)+raw[6:],False)

if __name__=='__main__':
    main()
