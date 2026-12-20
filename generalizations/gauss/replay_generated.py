#!/usr/bin/env python3
"""Replay generated modules using a pinned, read-only Lean dependency cache.

Output .olean files and source-hash stamps are local to the lane. A failed
module is not stamped. A restart can skip earlier successful identical jobs.
"""
import argparse, concurrent.futures, functools, hashlib, os, pathlib, re, subprocess, time
root = pathlib.Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('source',type=pathlib.Path)
ap.add_argument('module',help='eg GaussDoubleGenerated')
ap.add_argument('--shared',type=pathlib.Path,default=pathlib.Path(os.environ.get('GAUSS_PALOMAR',root/'.build'/'palomar')))
ap.add_argument('--olean',type=pathlib.Path,default=root/'.build'/'olean')
ap.add_argument('--jobs',type=int,default=1)
ap.add_argument('--lean-memory',type=int,help='Lean memory cap per worker, in MB')
ap.add_argument('--lean-threads',type=int,help='bounded Lean threads per worker (default: Lean’s default)')
ap.add_argument('--fresh',action='store_true',help='ignore all previous module stamps')
ap.add_argument('--from-shard',type=int,default=0)
ap.add_argument('--max-shards',type=int)
ap.add_argument('--only-prelude',action='store_true')
ap.add_argument('--phase',choices=['all','snapshot','factor','rows','kept','early-three','three'],default='all')
ap.add_argument('--lean',type=pathlib.Path,default=pathlib.Path.home()/'.elan'/'toolchains'/'leanprover--lean4---v4.36.0'/'bin'/'lean')
a=ap.parse_args()
a.source=a.source.resolve(); a.olean=a.olean.resolve()
assert 1<=a.jobs<=5 and a.source.is_dir()
assert a.lean_threads is None or a.lean_threads>0
repo=subprocess.check_output(['git','-C',str(root),'rev-parse','--show-toplevel'],text=True).strip()
assert subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip() == '927929b7a62949cc539679772aafe18cdd0842fc'
pinned='064826230832ae3fdbad50cc0b242df1a528839b'
rev=subprocess.check_output(['git','-C',str(a.shared),'rev-parse','HEAD'],text=True).strip()
assert rev==pinned,rev
mathlib=a.shared/'.lake'/'packages'/'mathlib'
mrev=subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()
assert mrev=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842',mrev
leanver=subprocess.check_output([a.lean,'--version'],text=True).strip()
assert 'version 4.36.0' in leanver and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in leanver
a.olean.mkdir(parents=True,exist_ok=True)
libs=[a.olean,root/'.build'/'olean',a.shared/'.lake'/'build'/'lib'/'lean']
libs+=list((a.shared/'.lake'/'packages').glob('*/.lake/build/lib/lean'))
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)))
assert all(f.is_dir() for f in libs),libs
name=a.module
cert=a.source/(name+'.lean')
sub=a.source/name
assert cert.is_file()
track=(['GaussCore','GaussDoubleSieve','GaussFastJump','GaussPrimeWitness'] if 'Double' in name else
       ['GaussCore','GaussDoubleSieve','GaussOddSieve','GaussThreeSieve','GaussSmallPrime','GaussPrimeWitness'])
if 'Kernel' in name:
    track.append('GaussKernelOdd')
    if 'Double' in name:track.append('GaussKernelDouble')
track_files=[root/(t+'.lean') for t in track]
base_hash=hashlib.sha256((leanver+'|'+rev+'|'+mrev).encode()+b''.join(
    f.name.encode()+f.read_bytes() for f in track_files)+cert.read_bytes()).digest()

@functools.lru_cache(maxsize=None)
def fingerprint(src):
    raw=src.read_bytes()
    imports=re.findall(rb'^\s*(?:public )?import (?:all )?([^\s]+)',raw,re.M)
    dig=hashlib.sha256(base_hash+raw)
    for mod in imports:
        dep=a.source/(mod.decode().replace('.','/')+'.lean')
        if dep.is_file():dig.update(fingerprint(dep))
        elif mod==b'GaussOddKept':
            for t in ('GaussOddKept','GaussOddFast','GaussOddTight','GaussOddProfile'):
                dig.update((root/(t+'.lean')).read_bytes())
    return dig.digest()

def one(src):
    rel=src.relative_to(a.source)
    o=a.olean/rel.with_suffix('.olean')
    stamp=o.with_suffix('.sha256')
    log=o.with_suffix('.log')
    o.parent.mkdir(parents=True,exist_ok=True)
    hh=fingerprint(src).hex()
    if not a.fresh and o.is_file() and o.with_suffix('.olean.server').is_file() and stamp.is_file():
        have=stamp.read_text().strip()
        # The v1 dense/sparse double shard hash already included its only
        # generated import (the base header). No transitive dependency otherwise.
        legacy=(src.parent==sub and 'Double' in name and re.fullmatch(r'B[0-9]+[.]lean',src.name)
                and have==hashlib.sha256(base_hash+src.read_bytes()).hexdigest())
        if have==hh or legacy:
            if legacy:stamp.write_text(hh+'\n')
            return str(rel),0,True,0
    stamp.unlink(missing_ok=True)
    start=time.monotonic()
    threads=['-j',str(a.lean_threads)] if a.lean_threads is not None else []
    memory=['-M',str(a.lean_memory)] if a.lean_memory is not None else []
    with log.open('w') as err:
        proc=subprocess.Popen([a.lean,*threads,*memory,'-s','65536','-R',a.source,'-o',o,src],
            cwd=a.source,env=env,stdout=err,stderr=err)
        mem=0
        while proc.poll() is None:
            try:
                lines=pathlib.Path(f'/proc/{proc.pid}/status').read_text()
                hit=re.search(r'^VmRSS:\s*(\d+)',lines, re.M)
                if hit:mem=max(mem,int(hit.group(1)))
            except FileNotFoundError:pass
            time.sleep(.2)
        rc=proc.returncode
    t=time.monotonic()-start
    if rc!=0:
        raise RuntimeError(f'{rel}: exit {rc} after {t:.2f}s peak~{mem//1024}MB; {log.read_text()[-4000:]}')
    stamp.write_text(hh+'\n')
    return str(rel),t,False,mem

def say(row):
    x,t,s,m=row
    print(f'{x}: '+('cached' if s else f'{t:.2f}s peak~{m/1024:.0f}MB'),flush=True)

print(leanver,flush=True)
say(one(cert))
if a.only_prelude:exit()
def replay(shards,query=None):
    if query is None:query=shards
    if not query:return
    start=time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        work={ex.submit(one,f):f for f in query}
        for future in concurrent.futures.as_completed(work):
            try:say(future.result())
            except RuntimeError as err:
                print(err,flush=True)
                for x in work:x.cancel()
                raise SystemExit(1)
    print(f'successful shard verification {len(query)}/{len(shards)} in {time.monotonic()-start:.1f}s',flush=True)

def group(pattern):
    shards=sorted(sub.glob(pattern))
    query=shards[a.from_shard:]
    if a.max_shards is not None:query=query[:a.max_shards]
    replay(shards,query)
    return len(query)==len(shards)

def ifpresent(p):
    x=sub/p
    if x.is_file():say(one(x))

if 'Double' in name:
    if group('B*.lean'):
        for aggregate in ('All.lean','Middle.lean','Tail.lean'):
            ifpresent(aggregate)
else:
    if a.phase in ['all','snapshot']:
        replay(sorted(sub.glob('S[0-9]*.lean')))
        ifpresent('Snapshot.lean')
    if a.phase in ['all','factor']:
        if group('F[0-9]*.lean'):ifpresent('FactorAll.lean')
    if a.phase=='rows' or (a.phase=='all' and not (sub/'KeptAll.lean').is_file()):
        if group('B[0-9]*.lean'):ifpresent('RowsAll.lean')
    if a.phase in ['all','kept']:
        if group('K[0-9]*.lean'):ifpresent('KeptAll.lean')
    if a.phase in ['all','early-three']:
        if group('E[0-9]*.lean'):ifpresent('EarlyAll.lean')
    if a.phase in ['all','three']:
        ifpresent('StartThree.lean')
        if group('T[0-9]*.lean'):ifpresent('ThreeAll.lean')
