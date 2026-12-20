#!/usr/bin/env python3
"""Re-elaborate only legacy local wrappers as Lean module imports.
No mathematical source term is changed. Existing OAI, Mathlib and finite
proof modules remain verified inputs; none is regenerated or overwritten.
"""
from pathlib import Path
import argparse,os,re,subprocess,time
from replay_farey import PIN,DEFAULT,STD,atomic_text

ROOT=Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('divisors_source',type=Path);p.add_argument('kihel_source',type=Path)
p.add_argument('palomar_source',type=Path);p.add_argument('--lean',type=Path,default=DEFAULT);p.add_argument('--memory',type=int,default=3800)
a=p.parse_args();d=a.divisors_source.resolve();kihel=a.kihel_source.resolve();pal=a.palomar_source.resolve()
old=d/'analytic-deps/olean';cut=ROOT/'.cutoff-core/olean';finite=ROOT/'.build/olean'
assert (finite/'KihelFareyFinite.olean').is_file() and (old/'KihelDivisorsBound.olean').is_file()
assert subprocess.check_output(['git','-C',pal/'.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip()=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
lean=a.lean.resolve();v=subprocess.check_output([lean,'--version'],text=True).strip();assert PIN in v
out=ROOT/'.literal';src=out/'src';o=out/'olean';logs=out/'log';stamps=out/'stamps'
for x in (src,o,logs,stamps):x.mkdir(parents=True,exist_ok=True)
paths=[o,finite,cut,old,*((pal/'.lake/packages').glob('*/.lake/build/lib/lean'))]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
pattern=re.compile(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9._]+)')
seen=set();ordered=[]
def visit(n):
    if n in seen:return
    seen.add(n)
    if n.startswith(('Mathlib.','OAI.','Threshold')) or n=='KihelLcmRecurrence':return
    f=next((x for b in [kihel,d,ROOT] if (x:=b/(n+'.lean')).is_file()),None)
    if f is None:return
    text=f.read_text()
    for x in pattern.findall(text):visit(x)
    ordered.append((n,f,text))
for m in ('KihelFareyLiteral',):visit(m)

def modularize(n,s):
    if re.search(r'(?m)^module\b',s):return s
    lines=s.splitlines(keepends=True)
    imp=[i for i,l in enumerate(lines) if l.startswith('import ')]
    assert imp
    for i in imp:lines[i]='public '+lines[i]
    extra={'KihelDivisorsMass':['Mathlib.Algebra.Order.Floor.Semifield']}.get(n,[])
    lines.insert(imp[-1]+1,''.join('import '+x+'\n' for x in extra)+'\n@[expose] public section\n')
    return 'module\n\n'+''.join(lines)

def run(n,s,output=True):
    f=src/(n+'.lean');r=o/(n+'.olean');l=logs/(n+'.log');st=stamps/(n+'.module.sha256')
    from hashlib import sha256
    h=sha256(s.encode()+v.encode()+b''.join((stamps/(x+'.module.sha256')).read_bytes()
      for x in pattern.findall(s) if (stamps/(x+'.module.sha256')).is_file())).hexdigest()
    if output and r.is_file() and r.with_suffix('.olean.server').is_file() and r.with_suffix('.olean.private').is_file() and st.is_file() and st.read_text().strip()==h:
        print('Reused module',n,flush=True);return
    atomic_text(f,s);st.unlink(missing_ok=True);start=time.monotonic()
    argv=[lean,'-j','1','-M',str(a.memory),'-s','65536','-R',src]
    if output:argv+=['-o',r]
    argv+=[f]
    with l.open('wb') as outp:
        k=subprocess.run(argv,env=env,cwd=src,stdout=outp,stderr=outp,timeout=240).returncode
    text=l.read_text()
    if k or 'error:' in text or 'sorryAx' in text or 'ofReduceBool' in text:
        raise RuntimeError(f'{n}: {k}: {text[-12000:]}')
    if output:atomic_text(st,h+'\n')
    print('Verified module',n,f'{time.monotonic()-start:.3f}s',flush=True)
    for line in text.splitlines():
        if 'depends on axioms:' in line:
            assert set(re.search(r'\[([^]]*)\]',line)[1].split(', '))<=STD,line
            print(line,flush=True)
    if not output:print(text,flush=True)

print(v,flush=True)
print('Local shadow modules:',[n for n,_,_ in ordered],flush=True)
for n,f,s in ordered:
    if n in ('KihelFareyKernel','KihelFareyExact','KihelFareySmall'):continue
    run(n,modularize(n,s))
run('CheckKihelFareyLiteral',modularize('CheckKihelFareyLiteral',(ROOT/'CheckKihelFareyLiteral.lean').read_text()),False)
