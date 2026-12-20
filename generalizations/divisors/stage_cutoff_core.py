#!/usr/bin/env python3
"""Rebuild only the existing analytic proof's Init/Lean arithmetic in isolation.
Source is read-only and unmodified. Nothing here proves the analytic bound.
"""
from pathlib import Path
from hashlib import sha256
import argparse,os,re,subprocess,sys,time
from replay_farey import PIN,DEFAULT,STD,atomic_text

p=argparse.ArgumentParser();p.add_argument('divisors_source',type=Path);p.add_argument('--out',type=Path,required=True)
p.add_argument('--lean',type=Path,default=DEFAULT);p.add_argument('--from-case',type=int,default=0)
p.add_argument('--limit',type=float,default=260);p.add_argument('--memory',type=int,default=1250);a=p.parse_args()
a.divisors_source=a.divisors_source.resolve();a.out=a.out.resolve()
assert a.out.parent==Path(__file__).resolve().parent and a.out!=a.divisors_source
assert a.from_case in range(0,800,20) and 600<=a.memory<=1350
lean=a.lean.resolve();v=subprocess.check_output([lean,'--version'],text=True).strip();assert PIN in v
src=a.out/'src';o=a.out/'olean';logs=a.out/'log';stamps=a.out/'stamps'
for d in (src,o,logs,stamps):d.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,LEAN_PATH=str(o))

def check(name,deps,expect):
    p=src/(name+'.lean');r=o/(name+'.olean');l=logs/(name+'.log');s=stamps/(name+'.sha256')
    h=sha256(p.read_bytes()+v.encode()+b''.join((stamps/(d+'.sha256')).read_bytes() for d in deps)).hexdigest()
    if r.is_file() and s.is_file() and s.read_text().strip()==h:
        print('Reused',name,flush=True);return
    s.unlink(missing_ok=True);start=time.monotonic()
    with l.open('wb') as out:
        k=subprocess.run([lean,'-j','1','-M',str(a.memory),'-s','65536','-R',src,'-o',r,p],
           cwd=src,env=env,stdout=out,stderr=out,timeout=a.limit).returncode
    text=l.read_text();assert k==0 and 'error:' not in text and 'sorryAx' not in text and 'ofReduceBool' not in text,(name,k,text[-2500:])
    line=next(s for s in text.splitlines() if s.startswith("'KihelDivisors."+expect+"'"))
    if 'depends on axioms:' in line:
        assert set(re.search(r'\[([^]]*)\]',line)[1].split(', '))<=STD,line
    else:assert line.endswith('does not depend on any axioms'),line
    atomic_text(s,h+'\n');print('Verified',name,f'{time.monotonic()-start:.3f}s',flush=True)

def moduleize(f, init_only=False):
    s=f.read_text()
    name,body=s.split('\n',1)
    assert name.startswith('import '),f
    if init_only:
        assert name=='import Lean'
        name='import Init'
    # This storage-only refactoring leaves every arithmetic definition and proof unchanged.
    atomic_text(f,'module\n\npublic '+name+'\n\n@[expose] public section\n'+body)

r='KihelLcmRecurrence';g='KihelGeneratedLcm' 
# Do not adapt the previously checked mathematics or change its source tree.
(src/(r+'.lean')).write_bytes((a.divisors_source/(r+'.lean')).read_bytes())
moduleize(src/(r+'.lean'),init_only=True)
check(r,[],'extend_add')
subprocess.run([sys.executable,a.divisors_source/'make_lcm_shards.py','40000','100'],cwd=src,check=True)
moduleize(src/(g+'.lean'))
check(g,[r],'anchor_40000')
for j in range(a.from_case,800,20):
    name=f'Threshold{j}'
    subprocess.run([sys.executable,a.divisors_source/'make_lcm_bounds_threshold.py','20',str(j),str(src/(name+'.lean'))],cwd=src,check=True)
    moduleize(src/(name+'.lean'))
    check(name,[r,g],f'comparison_{8000+40*(j+19)}')
