#!/usr/bin/env python3
"""Join only a completed prefix of the core replay; validate proof availability."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,re,subprocess,time
from replay_farey import PIN,DEFAULT,STD,type_of,atomic_text

ROOT=Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('through',type=int);p.add_argument('--build',type=Path,default=ROOT/'.build');p.add_argument('--lean',type=Path,default=DEFAULT);p.add_argument('--memory',type=int,default=1000);a=p.parse_args()
b=a.build.resolve();src=b/'src';o=b/'olean';log=b/'log';stamps=b/'stamps'
lean=a.lean.resolve();v=subprocess.check_output([lean,'--version'],text=True).strip();assert PIN in v
cwd=src;env=dict(os.environ,LEAN_PATH=str(o))
all_nodes=json.loads((b/'source-manifest.json').read_text())['leaves']
nodes=[j for j in all_nodes if j['hi']<=a.through+1]
assert nodes and nodes[0]['lo']==9 and nodes[-1]['hi']==a.through+1
assert all(x['hi']==y['lo'] for x,y in zip(nodes,nodes[1:]))
for j in nodes:
    n=j['name']; assert (stamps/(n+'.sha256')).is_file() and (o/(n+'.olean')).is_file(),n
    report=(log/(n+'.log')).read_text(); assert 'sorryAx' not in report and 'error:' not in report,n

def run(n,s,deps,decl):
    p=src/(n+'.lean');r=o/(n+'.olean');l=log/(n+'.log');st=stamps/(n+'.sha256')
    h=sha256(s.encode()+v.encode()+b''.join((stamps/(d+'.sha256')).read_bytes() for d in deps)).hexdigest()
    if r.is_file() and r.with_suffix('.olean.server').is_file() and r.with_suffix('.olean.private').is_file() and st.is_file() and st.read_text().strip()==h:
        print('Reused',n,flush=True);return
    atomic_text(p,s);st.unlink(missing_ok=True);start=time.monotonic()
    with l.open('wb') as out:
        k=subprocess.run([lean,'-j','1','-M',str(a.memory),'-s','65536','-R',src,'-o',r,p],
            env=env,cwd=cwd,stdout=out,stderr=out,timeout=120).returncode
    text=l.read_text();assert k==0 and 'error:' not in text and 'sorryAx' not in text and 'ofReduceBool' not in text,(n,k,text[-2500:])
    line=next(s for s in text.splitlines() if s.startswith("'KihelFarey."+decl+"'"))
    if 'depends on axioms:' in line:assert set(re.search(r'\[([^]]*)\]',line)[1].split(', '))<=STD,line
    else:assert line.endswith('does not depend on any axioms'),line
    atomic_text(st,h+'\n');print('Verified',n,f'{time.monotonic()-start:.3f}s',flush=True)

while len(nodes)>1:
    nxt=[]
    for i in range(0,len(nodes),12):
        seq=nodes[i:i+12]
        if len(seq)==1:nxt.append(seq[0]);continue
        lo,hi=seq[0]['lo'],seq[-1]['hi']
        name=f'KihelFareyAggregate_{lo}_{hi}'
        text='module\n\n'+''.join(f"public import {d['name']}\n" for d in seq)
        text+='\npublic section\nnamespace KihelFarey\n'+type_of(lo,hi)
        for j in seq[:-1]:
            u,vv=j['lo'],j['hi']
            text+=f'  by_cases stop{vv} : n<{vv}\n  · exact band_{u}_{vv} (by omega) stop{vv} hQ hd\n'
        j=seq[-1];text+=f"  exact band_{j['lo']}_{j['hi']} (by omega) hi hQ hd\n"
        text+=f'#print axioms band_{lo}_{hi}\nend KihelFarey\n'
        run(name,text,[j['name'] for j in seq],f'band_{lo}_{hi}')
        nxt.append({'name':name,'lo':lo,'hi':hi})
    nodes=nxt
root=nodes[0]['name'];n=a.through;hi=n+1
text=f'''module

public import {root}
public import KihelFareySmall

public section
namespace KihelFarey

theorem finite_through_{n} {{n Q y : Nat}} (hn : 0<n) (hb : n≤{n}) (hQ : 0<Q) (hd : Q ∣ divProd n) :
    factorial n/Q+1=y^2 ↔ Solutions n Q y := by
  refine ⟨?_,candidates_sound⟩
  intro h
  by_cases hsmall : n≤8
  · exact finite_small hn hsmall hQ hd h
  · exact False.elim (band_9_{hi} (by omega) (by omega) hQ hd h)

#print axioms finite_through_{n}
end KihelFarey
'''
name=f'KihelFareyPrefix{n}';run(name,text,[root,'KihelFareySmall'],f'finite_through_{n}')
print((log/(name+'.log')).read_text().strip(),flush=True)
