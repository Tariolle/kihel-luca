#!/usr/bin/env python3
"""Receive a manually replayed Gauss tail without trusting the returned olean.
Extract only the expected facets, then recheck proof bodies with the pinned kernel.
The source directory is the exact previously delivered portable packet.
"""
import argparse,concurrent.futures,hashlib,json,os,pathlib,re,shutil,stat,subprocess,zipfile

p=argparse.ArgumentParser()
p.add_argument('bundle',type=pathlib.Path)
p.add_argument('source',type=pathlib.Path)
p.add_argument('out',type=pathlib.Path,help='new private directory to hold checked objects')
p.add_argument('--lean',default='lean')
p.add_argument('--jobs',type=int,default=2,help='parallel independent kernel module checks')
p.add_argument('--fresh-all',action='store_true',help='also replay the entire locally joined proof from an empty environment')
p.add_argument('--inspect-only',action='store_true',help='check format and manifest only; result is not verified')
a=p.parse_args()
assert 1<=a.jobs<=5
a.bundle=a.bundle.resolve()
a.source=a.source.resolve()
a.out=a.out.resolve()
manifest=(a.source/'SHA256SUMS.txt').read_bytes()
for line in manifest.decode().splitlines():
    d,f=line.split('  ',1)
    assert hashlib.sha256((a.source/f).read_bytes()).hexdigest()==d,f
expected_source=hashlib.sha256(manifest).hexdigest()
lean=shutil.which(a.lean)
assert lean
v=subprocess.check_output([lean,'--version'],text=True).strip()
assert 'version 4.36.0' in v and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in v
prefix=pathlib.Path(subprocess.check_output([lean,'--print-prefix'],text=True).strip())
bl=prefix/'bin'
assert a.bundle.stat().st_size<=64*1024*1024
name='GaussDoubleKernelGenerated'
stems=['GaussKernelOdd','GaussKernelDouble',name,name+'/Tail',*[name+'/'+f'B{i*64:05}' for i in range(400,477)]]
exts=('.olean','.olean.private','.olean.server','.ir','.ir.sig','.sha256','.log')
expected={stem+x for stem in stems for x in exts}|{'result.json','source-SHA256SUMS.txt'}
required={stem+x for stem in stems for x in ('.olean','.olean.server')}
assert not a.out.exists(), 'choose a fresh verification output directory'
with zipfile.ZipFile(a.bundle) as z:
    names=[f.filename for f in z.infolist()]
    assert len(set(names))==len(names)
    assert set(names)<=expected and required<=set(names)
    assert sum(f.file_size for f in z.infolist())<=92*1024*1024
    for f in z.infolist():
        assert f.file_size<=16*1024*1024 and not stat.S_ISLNK(f.external_attr>>16),f.filename
    assert z.read('source-SHA256SUMS.txt')==manifest
    md=json.loads(z.read('result.json'))
    assert md['scope']=='full' and md['checked_shards']==77
    assert md['first_shard']=='B25600' and md['last_shard']=='B30464'
    assert md['source_manifest_sha256']==expected_source
    assert 'version 4.36.0' in md['lean_version'] and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in md['lean_version']
    assert z.testzip() is None
    if a.inspect_only:
        print('Archive format and manifest match; proof objects have NOT been verified.')
        raise SystemExit(0)
    a.out.mkdir(parents=True)
    for f in z.infolist():
        # Validate all members, but no IR is needed from another host.
        if f.filename.endswith(('.ir','.ir.sig')):continue
        item=a.out/f.filename
        item.parent.mkdir(parents=True,exist_ok=True)
        with z.open(f) as fi,item.open('xb') as fo:shutil.copyfileobj(fi,fo)

exe=bl/('leanchecker.exe' if os.name=='nt' else 'leanchecker')
assert exe.is_file()
baseenv=dict(os.environ,PATH=str(bl)+os.pathsep+os.environ.get('PATH',''))
trusted=a.out/'trusted-init-base'
trusted.mkdir()
trustenv=dict(baseenv,LEAN_PATH=str(trusted))
roots=['GaussKernelOdd','GaussKernelDouble',name]
def compile_src(stem,dst,env):
    file=a.source/(stem+'.lean')
    target=dst/(stem+'.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    s=subprocess.check_output([lean,'-j','1','-s','65536','-R',str(a.source),'-o',str(target),str(file)],
                              cwd=a.source,env=env,text=True,encoding='utf-8')
    target.with_suffix('.local-compile.log').write_text(s,encoding='utf-8')
    return s
for stem in roots:
    compile_src(stem,trusted,trustenv)
    for x in exts:
        f=trusted/(stem+x)
        if f.is_file():shutil.copy2(f,a.out/(stem+x))

def check_module(stem):
    stage=a.out/'module-checks'/stem.split('/')[-1]
    stage.mkdir(parents=True)
    for x in ('.olean','.olean.server','.olean.private','.ir','.ir.sig'):
        f=a.out/(stem+x)
        if f.is_file():
            g=stage/(stem+x)
            g.parent.mkdir(parents=True,exist_ok=True)
            shutil.copy2(f,g)
    # Lean resolves a module's package from its visible directory stem.
    # Place the locally rebuilt roots in the same isolated stage; a separate
    # path entry would be masked by the shard's GaussDoubleKernelGenerated/.
    # No other returned B shard can justify a declaration.
    for root in roots:
        for ext in ('.olean','.olean.server','.olean.private','.ir','.ir.sig'):
            j=trusted/(root+ext)
            if j.is_file():shutil.copy2(j,stage/(root+ext))
    env=dict(baseenv,LEAN_PATH=str(stage))
    mod=stem.replace('/','.')
    f=subprocess.run([exe,'-v',mod],cwd=a.source,env=env,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8')
    (stage/'proof-body-recheck.log').write_text(f.stdout,encoding='utf-8')
    if f.returncode!=0:raise RuntimeError(f'{mod}: {f.stdout}')
    return mod
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
    tasks=[ex.submit(check_module,stem) for stem in stems[4:]]
    try:
        for done in concurrent.futures.as_completed(tasks):
            print('Kernel-rechecked',done.result(),flush=True)
    except BaseException:
        for task in tasks:task.cancel()
        raise
env=dict(baseenv,LEAN_PATH=str(a.out))
# Rebuild the aggregator from trusted source rather than relying on its
# returned binary or log. It uses only the independently replayed B shards.
compile_src(name+'/Tail',a.out,env)
if a.fresh_all:
    subprocess.run([exe,'--fresh','-v',name+'.Tail'],cwd=a.source,env=env,check=True)
type_line=re.search(r'^theorem tailBlocks : (.+) :=$',(a.source/name/'Tail.lean').read_text(),re.M)[1]
check='\n'.join([f'import {name}.Tail',f'open {name} KihelGauss.KernelDouble',
                 'example : '+type_line+' := tailBlocks', '#print axioms tailBlocks',''])
(a.out/'VerifyExactTail.lean').write_text(check,encoding='utf-8')
s=subprocess.check_output([lean,'-j','1',str(a.out/'VerifyExactTail.lean')],cwd=a.out,env=env,text=True,encoding='utf-8')
(a.out/'verified-axioms.log').write_text(s,encoding='utf-8')
target="'GaussDoubleKernelGenerated.tailBlocks'"
line=s.strip()
if line!=target+" does not depend on any axioms":
    m=re.fullmatch(re.escape(target)+r" depends on axioms: \[([^]]*)\]",line)
    assert m,line
    axioms={x.strip() for x in m[1].split(',') if x.strip()}
    assert axioms<={'propext','Quot.sound'},line
print(s.strip())
print('Returned proof bodies and exact tail statement verified.')
