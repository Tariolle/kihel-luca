"""Compile, log, and resume the equation (9) finite cover. Python 3.9+."""
import argparse, concurrent.futures, hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path
from time import monotonic

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--lean',default='lean')
    p.add_argument('--pilot',type=Path,default=Path(__file__).with_name('KihelLuca9PackedPilot.lean'))
    p.add_argument('--lo',type=int,default=8)
    p.add_argument('--hi',type=int,default=1000000)
    p.add_argument('--shard',type=int,default=4096)
    p.add_argument('--chunk',type=int,default=64)
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--timeout',type=int,default=300)
    a=p.parse_args()
    if not 8<=a.lo<a.hi<=1000000 or min(a.shard,a.jobs,a.timeout)<1 or not 1<=a.chunk<=256:
        p.error('invalid range or setting')
    source=Path(__file__).with_name('generate_replay9.py').resolve()
    cert=a.certificate.resolve()
    out=a.output.resolve()
    lean=shutil.which(a.lean)
    if lean is None: p.error('Lean executable not found')
    lean=os.path.abspath(lean)
    env=os.environ.copy()
    entries=env.get('LEAN_PATH','').split(os.pathsep)
    env['LEAN_PATH']=os.pathsep.join([str(out)]+[os.path.abspath(x) for x in entries if x])
    version=subprocess.check_output([lean,'--version'],text=True,env=env)
    if 'version 4.36.0,' not in version or '611c117b' not in version:
        p.error('expected Lean v4.36.0 commit 611c117b')
    out.mkdir(parents=True,exist_ok=True)
    identity={'version':version,'generator':sha(source),'runner':sha(Path(__file__)),
              'certificate':sha(cert),'pilot':sha(a.pilot),'lean_path':env['LEAN_PATH']}
    def build(name, contents, dependencies='', allow_resume=True):
        src=out/(name+'.lean'); product=out/(name+'.olean')
        pending=out/(name+'.tmp.olean'); log=out/(name+'.log'); stamp=out/(name+'.json')
        expected={'identity':identity,'source':hashlib.sha256(contents).hexdigest(),
                  'dependencies':dependencies}
        if allow_resume and all(x.is_file() for x in (src,product,log,stamp)):
            try:
                if sha(src)==expected['source'] and json.loads(stamp.read_text())==dict(expected,olean=sha(product)):
                    print(name,'resumed',flush=True)
                    return product
            except (OSError,ValueError):
                pass
        for stale in (stamp,pending): stale.unlink(missing_ok=True)
        src.write_bytes(contents)
        start=monotonic()
        with log.open('wb') as f:
            cmd=[lean,'-j','1','-o',pending.name,src.name]
            try:
                subprocess.run(cmd,check=True,env=env,cwd=out,stdout=f,stderr=subprocess.STDOUT,timeout=a.timeout)
            except (subprocess.CalledProcessError,subprocess.TimeoutExpired):
                raise RuntimeError(f'{name} failed; see {log}') from None
        pending.replace(product)
        stamp.write_text(json.dumps(dict(expected,olean=sha(product)),sort_keys=True)+'\n')
        print(name,f'{monotonic()-start:.2f}s',flush=True)
        return product
    pilot=build('KihelLuca9PackedPilot',a.pilot.read_bytes())
    ph=sha(pilot)
    spans=[(lo,min(lo+a.shard,a.hi)) for lo in range(a.lo,a.hi,a.shard)]
    def shard(span):
        lo,hi=span; name=f'KihelReplay9_{lo}_{hi}'
        data=subprocess.check_output([sys.executable,str(source),str(cert),str(lo),str(hi),'--chunk',str(a.chunk)])
        decl=re.search(rb'^theorem (cover_\d+_\d+) : Cover testFactors step \d+ \d+ (\d+) (\d+) :=',data,re.M)
        if not decl: raise RuntimeError(f'no cover declaration in {name}')
        mod=build(name,data,ph)
        return (name,*(x.decode() for x in decl.groups()),sha(mod))
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
        results=list(pool.map(shard,spans))
    if (a.lo,a.hi)!=(8,1000000): return
    names=[row[1] for row in results]
    initial,last=results[0][2],results[-1][3]
    assert initial=='40320' and all(l[3]==r[2] for l,r in zip(results,results[1:]))
    def join(items):
        if len(items)==1: return items[0]
        i=len(items)//2
        return f'(.join {join(items[:i])} {join(items[i:])})'
    imports='\n'.join('import '+r[0] for r in results)
    final=f'''{imports}
namespace KihelLuca9.Replay
open KihelLuca9.Packed Kihel.Certificate.StatefulWide
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem completeCover : Cover testFactors step 8 1000000 40320 {last} :=
  {join(names)}
theorem finiteExclusion {{n y : Nat}} (lo : 8 ≤ n) (hi : n < 1000000) :
    KihelLuca9.prodNondiv n + 1 ≠ y^2 :=
  finite_of_cover completeCover lo hi
#print axioms completeCover
#print axioms finiteExclusion
end KihelLuca9.Replay
'''
    build('KihelReplay9Final',final.encode(),':'.join(r[4] for r in results))
if __name__=='__main__': main()
