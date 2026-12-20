#!/usr/bin/env python3
"""Generate and replay exact, bounded Lean Core quotient certificates.
No external dependency other than Lean 4.36.0 and Python. Stamps are local and
bind source, Lean version and direct dependency fingerprints. One worker only.
"""
from pathlib import Path
import argparse,concurrent.futures,hashlib,json,os,re,resource,subprocess,sys,time
from farey_scan import HEADER,data,row_source

ROOT=Path(__file__).resolve().parent
PIN='611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPECIAL={9,10,12}
DEFAULT=Path.home()/'.elan'/'toolchains'/'leanprover--lean4---v4.36.0'/'bin'/'lean'
STATIC=['KihelFareyKernel','KihelFareyExact','KihelFareyAnchors','KihelFareySmall']
STD={'propext','Classical.choice','Quot.sound'}

def sha(x):return hashlib.sha256(x).hexdigest()

def atomic_text(p,text):
    p.parent.mkdir(parents=True,exist_ok=True)
    t=p.with_suffix(p.suffix+'.tmp');t.write_text(text);t.replace(p)

def type_of(lo,hi):
    return (f'theorem band_{lo}_{hi} {{n Q y : Nat}} (lo : {lo} ≤ n) (hi : n < {hi}) '
            '(hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by\n')

def band(lo,hi):
    s=type_of(lo,hi)
    for n in range(lo,hi):
        s+=f'  by_cases hn{n} : n={n}\n  · subst n; exact exclude_{n} hQ hd\n'
    return s+'  omega\n'+f'#print axioms band_{lo}_{hi}\n'

def staged(a,b,batch,mode,src,manifest):
    key=sha((f'{a}|{b}|{batch}|{mode}|'+sha((ROOT/'replay_farey.py').read_bytes())+'|'+
             sha((ROOT/'farey_scan.py').read_bytes())).encode())
    if manifest.is_file():
        dat=json.loads(manifest.read_text())
        if dat['generation_key']==key:
            if all((src/(j['name']+'.lean')).is_file() and
                   sha((src/(j['name']+'.lean')).read_bytes())==j['source_sha256'] for j in dat['leaves']):
                return dat
    fac=1;rows=[];cases=0;total_pairs=total_blocks=0;leaves=[];start=time.monotonic()
    for n in range(1,b+1):
        fac*=n
        if n<a:continue
        if not rows:lo=n
        if n in SPECIAL:
            rows.append('')
        else:
            F,T,S,exps,ws=data(n,fac)
            if any(w is None for r,w in ws):
                raise RuntimeError(f'missing exact Farey bracket at n={n}, cores {[r for r,w in ws if w is None]}')
            cases+=len(ws)
            pairs=blocks=1
            for p,k in exps:
                pairs*=k+1;blocks*=k//32+1 if p in (2,3) else k+1
            total_pairs+=pairs;total_blocks+=blocks
            rows.append(row_source(n,F,T,S,exps,ws,mode))
        if len(rows)<batch and n<b:continue
        name=f'KihelFareyCases_{lo}_{n+1}'
        # Align the proof script and theorem interface across special/non-special indices.
        text=(HEADER.replace('public import KihelFareyAnchors\n','public import KihelFareyAnchors\npublic import KihelFareySmall\n')+
              ''.join(rows)+band(lo,n+1)+'end KihelFarey\n')
        dest=src/(name+'.lean')
        if not dest.is_file() or dest.read_text()!=text:atomic_text(dest,text)
        leaves.append({'name':name,'lo':lo,'hi':n+1,'source_sha256':sha(text.encode())})
        rows=[]
        if len(leaves)%100==0:print(f'Generated {len(leaves)} batches through {n}',flush=True)
    dat={'generation_key':key,'leaves':leaves,'core_certificates':cases,
         'pairs_for_farey_rows':total_pairs,'rectangles_for_farey_rows':total_blocks}
    atomic_text(manifest,json.dumps(dat,indent=2)+'\n')
    print(f'Generated {len(leaves)} batches, {cases} cores in {time.monotonic()-start:.1f}s',flush=True)
    return dat

def main():
    p=argparse.ArgumentParser();p.add_argument('--lo',type=int,default=9);p.add_argument('--hi',type=int,default=7999)
    p.add_argument('--batch',type=int,default=10);p.add_argument('--lean',type=Path,default=DEFAULT)
    p.add_argument('--build',type=Path,default=ROOT/'.build');p.add_argument('--mode',choices=('root','hex','decimal'),default='root')
    p.add_argument('--jobs',type=int,default=1);p.add_argument('--limit',type=float,default=180);p.add_argument('--memory',type=int,default=1080)
    a=p.parse_args(); assert 9<=a.lo<=a.hi and 1<=a.batch<=25 and 500<=a.memory<=1350 and 1<=a.jobs<=2
    lean=a.lean.resolve(); version=subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.36.0' in version and PIN in version,version
    build=a.build.resolve();src=build/'src';o=build/'olean'; log=build/'log';stamps=build/'stamps'
    for d in (src,o,log,stamps):d.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,LEAN_PATH=str(o))
    print(version,flush=True)
    def run(name,source,dep=(),expect=None):
        raw=source.read_bytes(); obj=o/(name+'.olean');st=stamps/(name+'.sha256');lg=log/(name+'.log')
        hh=sha(raw+version.encode()+b''.join((stamps/(d+'.sha256')).read_bytes() for d in dep))
        if obj.is_file() and obj.with_suffix('.olean.server').is_file() and obj.with_suffix('.olean.private').is_file() and st.is_file() and st.read_text().strip()==hh:
            return 0
        st.unlink(missing_ok=True)
        t=time.monotonic()
        with lg.open('wb') as f:
            rc=subprocess.run([lean,'-j','1','-M',str(a.memory),'-s','65536','-R',source.parent,'-o',obj,source],
                cwd=source.parent,env=env,stdout=f,stderr=f,timeout=a.limit).returncode
        elapsed=time.monotonic()-t; out=lg.read_text()
        if rc or 'error:' in out or 'sorryAx' in out or 'ofReduceBool' in out:
            raise RuntimeError(f'{name}: exit {rc}, after {elapsed:.2f}s: {out[-3000:]}')
        if expect:
            for decl in expect:
                prefix="'KihelFarey."+decl+"'"
                row=next((x for x in out.splitlines() if x.startswith(prefix)), '')
                if 'depends on axioms:' in row:
                    ax=set(re.search(r'\[([^]]*)\]',row)[1].split(', '));assert ax<=STD,(name,row)
                else:
                    assert row.endswith('does not depend on any axioms'),(name,row)
        assert obj.is_file() and obj.with_suffix('.olean.private').is_file(),name
        atomic_text(st,hh+'\n')
        print(f'Verified {name} in {elapsed:.3f}s',flush=True)
        return elapsed
    run(STATIC[0],ROOT/(STATIC[0]+'.lean'),expect=['Gap.sound'])
    run(STATIC[1],ROOT/(STATIC[1]+'.lean'),STATIC[:1],expect=['exclude'])
    anchor_bound=a.hi//100*100
    anc=src/'KihelFareyAnchors.lean'
    # Generator is deterministic; only the file in our build directory is written.
    subprocess.run([sys.executable,ROOT/'make_anchors.py',str(anchor_bound)],cwd=src,check=True)
    run(STATIC[2],anc,STATIC[:2],expect=[f'anchor_{anchor_bound}'])
    run(STATIC[3],ROOT/(STATIC[3]+'.lean'),STATIC[:2],expect=['exclude_9','exclude_10','exclude_12','finite_small'])
    dat=staged(a.lo,a.hi,a.batch,a.mode,src,build/'source-manifest.json')
    leaves=dat['leaves'];start=time.monotonic();fresh=0;cached=0
    def leaf(j):
        name=j['name'];lo,hi=j['lo'],j['hi']
        names=[f'band_{lo}_{hi}',*[f'exclude_{n}' for n in range(lo,hi) if n not in SPECIAL]]
        return run(name,src/(name+'.lean'),STATIC,names)
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        # Limited windows prevent a single invalid proof from queueing the entire remainder.
        for start_at in range(0,len(leaves),20):
            window=leaves[start_at:start_at+20]
            for k,t in enumerate(ex.map(leaf,window),start_at+1):
                hi=leaves[k-1]['hi']
                if t:fresh+=1
                else:cached+=1
                if k%10==0 or k==len(leaves):
                    print(f'Coverage {k}/{len(leaves)} batches through n={hi-1}, elapsed {time.monotonic()-start:.1f}s, fresh={fresh}, reused={cached}',flush=True)
    nodes=leaves
    while len(nodes)>1:
        nxt=[]
        for k in range(0,len(nodes),12):
            seq=nodes[k:k+12]
            if len(seq)==1:nxt.append(seq[0]);continue
            lo,hi=seq[0]['lo'],seq[-1]['hi'];assert all(x['hi']==y['lo'] for x,y in zip(seq,seq[1:]))
            name=f'KihelFareyAggregate_{lo}_{hi}'
            text='module\n\n'+''.join(f"public import {d['name']}\n" for d in seq)
            text+='\npublic section\nnamespace KihelFarey\n'+type_of(lo,hi)
            for j in seq[:-1]:
                u,v=j['lo'],j['hi']
                text+=f'  by_cases stop{v} : n<{v}\n  · exact band_{u}_{v} (by omega) stop{v} hQ hd\n'
            j=seq[-1];text+=f"  exact band_{j['lo']}_{j['hi']} (by omega) hi hQ hd\n"
            text+=f'#print axioms band_{lo}_{hi}\nend KihelFarey\n'
            sp=src/(name+'.lean');atomic_text(sp,text)
            run(name,sp,[j['name'] for j in seq],[f'band_{lo}_{hi}']);nxt.append({'name':name,'lo':lo,'hi':hi})
        nodes=nxt
    top=nodes[0];print('Top exact range',top,flush=True)
    if a.lo==9 and a.hi==7999:
        text=f'''module

public import {top['name']}
public import KihelFareySmall

public section
namespace KihelFarey

theorem finite_classification {{n Q y : Nat}} (hn : 0<n) (hb : n<8000) (hQ : 0<Q) (hd : Q ∣ divProd n) :
    factorial n/Q+1=y^2 ↔ Solutions n Q y := by
  refine ⟨?_,candidates_sound⟩
  intro h
  by_cases hsmall : n≤8
  · exact finite_small hn hsmall hQ hd h
  · exact False.elim (band_9_8000 (by omega) hb hQ hd h)

#print axioms finite_classification
end KihelFarey
'''
        name='KihelFareyFinite';sp=src/(name+'.lean');atomic_text(sp,text)
        run(name,sp,[top['name'],'KihelFareySmall'],['finite_classification'])
    atomic_text(build/'result.json',json.dumps({'top':top,'through':a.hi,'leaf_modules':len(leaves),
      'fresh':fresh,'cached':cached,'kernel_elapsed':time.monotonic()-start,
      'peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss},indent=2)+'\n')

if __name__=='__main__':main()
