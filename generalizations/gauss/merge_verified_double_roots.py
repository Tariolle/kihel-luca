#!/usr/bin/env python3
"""Stage two verified disjoint Lean intervals under one physical namespace root."""
import argparse,hashlib,pathlib,shutil
ap=argparse.ArgumentParser()
ap.add_argument('middle',type=pathlib.Path)
ap.add_argument('tail',type=pathlib.Path)
ap.add_argument('out',type=pathlib.Path)
a=ap.parse_args()
name='GaussDoubleKernelGenerated'
exts=('.olean','.olean.server','.olean.private','.ir','.ir.sig')
# A module directory stem shadows a later LEAN_PATH entry of the same stem.
# Both intervals therefore belong in a single directory, with a byte-identical
# single trusted compiled header.
hm=(a.middle/(name+'.olean')).read_bytes()
ht=(a.tail/(name+'.olean')).read_bytes()
assert hm==ht,'regenerate both common headers with the pinned local toolchain'
sets=[(a.middle,192,400,'Middle'),(a.tail,400,477,'Tail')]
a.out.mkdir(parents=True,exist_ok=True)
for ext in exts:
    f=a.middle/(name+ext)
    if f.is_file():shutil.copy2(f,a.out/(name+ext))
(a.out/name).mkdir(exist_ok=True)
for source,first,stop,aggregate in sets:
    for root in [*[f'B{i*64:05}' for i in range(first,stop)],aggregate]:
        f=source/name/(root+'.olean')
        assert f.is_file(),f
        # Imported tail shards contribute only already checked theorem data.
        # Never stage their optional cross-platform IR as executable input.
        facets=exts if aggregate=='Middle' or root==aggregate else exts[:3]
        for ext in facets:
            f=source/name/(root+ext)
            if f.is_file():shutil.copy2(f,a.out/name/(root+ext))
print('Staged 208 VM and 77 independently replayed PC tail modules; common header SHA-256',hashlib.sha256(hm).hexdigest())
