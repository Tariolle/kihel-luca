#!/usr/bin/env python3
"""Regenerate pure Lean certificate files for Kihel–Luca (10), deterministically."""
import argparse, struct, sys
from pathlib import Path
from math import isqrt, prod
sys.set_int_max_str_digits(0)
a=argparse.ArgumentParser()
a.add_argument("--pilot-only",action="store_true")
a.add_argument("--fast",action="store_true",help="skip forced even, prime and inadmissible cases safely")
a=a.parse_args()
pre="Fast" if a.fast else ""
test="testFast" if a.fast else "test"
here=Path(__file__).absolute().parent
gen=here/"lean-app"/"KihelGenerated"
gen.mkdir(exist_ok=True)
ns="Kihel.Certificate.Finite"
header=lambda imports: "module\n"+"".join("public import "+m+"\n" for m in imports)+f"\n@[expose] public section\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\nnamespace {ns}\n"
def write(name, ims, source):
    src=header(ims)+source+f"\nend {ns}\n"
    out=gen/(name+".lean")
    if not out.exists() or out.read_text()!=src: out.write_text(src)
def tree(seq, join, cutoff=None, key=None):
    if len(seq)==1: return (key or str)(seq[0])
    mid=len(seq)//2
    l=tree(seq[:mid],join,cutoff,key)
    r=tree(seq[mid:],join,cutoff,key)
    return join(l,r,seq[mid][0] if cutoff else None)
qs=[]
for p in range(1000003,1001000,4):
    if all(p%d for d in range(2,isqrt(p)+1)): qs.append(p)
    if len(qs)==32: break
assert len(qs)==32
M=prod(qs)*1594331*4783043
B=64; lim=24911; bits=M.bit_length()
vals=[1]; x=1
for n in range(1,B*lim+1):
    x=x*n%M
    if n%B==0: vals.append(x)
assert len(vals)==lim+1
def pack(xs,bits):
    return sum(x << (bits*i) for i,x in enumerate(xs))
span=512; wordN=16
data=[]
for i in range(0,len(vals),span):
    d=f"Data{i//span:03d}"; fn=f"page{i//span:03d}";data.append((i,d,fn))
    ws=[(j,pack(vals[j:j+wordN],bits)) for j in range(i,min(i+span,len(vals)),wordN)]
    v=tree(ws,lambda l,r,t:f"(if i < {t} then {l} else {r})",True,lambda t:str(t[1]))
    write(d,["KihelFiniteTest"],f"def {fn} (i : ℕ) : ℕ := ({v} >>> ((i % {wordN}) * {bits})) % {2**bits}\n")
v=tree(data,lambda l,r,t:f"(if i < {t} then {l} else {r})",True,lambda t:f"{t[2]} i")
write("Snapshot",["KihelGenerated."+t[1] for t in data],f"def snapshot (i : ℕ) : ℕ := {v}\n")
rows=list(struct.unpack("<999999I",(here/"certificate.bin").read_bytes()))
cim=["KihelGenerated.Snapshot","KihelCover"]+(["KihelFastFinite"] if a.fast else [])
def rowproof(n,j):
    w=pack(rows[n-1:n-1+j],32)
    return f"org.Cover.chunk {n} {j} {w} (by decide +kernel)"
pilot=[(1,63),(1049,63),(999936,64)]
pilot_src="namespace org := Kihel.Certificate\n" if False else ""
for i,(n,j) in enumerate(pilot):
    expr=rowproof(n,j).replace("org.","Kihel.Certificate.")
    pilot_src+=f"theorem pilot{i} : Kihel.Certificate.Cover ({test} snapshot) {n} {n+j} :=\n  {expr}\n"
pilot_src+="theorem facPilot : Fac.Good M stride snapshot 24900 24911 :=\n  Fac.Good.block 24900 11 (by decide +kernel)\n"
write(pre+"Pilot",cim,pilot_src)
if a.pilot_only: sys.exit()
facparts=[]
for i in range(0,lim,512):
    name=f"Fact{i//512:03d}"
    end=min(i+512,lim)
    parts=[(j,min(64,end-j)) for j in range(i,end,64)]
    p=tree(parts,lambda l,r,_:f"Fac.Good.join ({l}) ({r})",
       key=lambda t:f"Fac.Good.block {t[0]} {t[1]} (by decide +kernel)")
    fn=f"factPart{i//512:03d}";facparts.append((i,name,fn))
    write(name,["KihelGenerated.Snapshot"],f"theorem {fn} : Fac.Good M stride snapshot {i} {end} :=\n  {p}\n")
p=tree(facparts,lambda l,r,_:f"Fac.Good.join ({l}) ({r})",key=lambda t:t[2])
write("FactAll",["KihelGenerated."+t[1] for t in facparts],f"theorem factAll : Fac.Good M stride snapshot 0 limit :=\n  {p}\n")
rowparts=[]
for i in range(1,1000000,8192):
    ix=(i-1)//8192;name=f"{pre}Rows{ix:03d}";fn=f"rows{ix:03d}"
    end=min(i+8192,1000000)
    parts=[(j,min(128,end-j)) for j in range(i,end,128)]
    p=tree(parts,lambda l,r,_:f"Kihel.Certificate.Cover.join ({l}) ({r})",
       key=lambda t:rowproof(*t).replace("org.","Kihel.Certificate."))
    rowparts.append((i,name,fn))
    write(name,cim,f"theorem {fn} : Kihel.Certificate.Cover ({test} snapshot) {i} {end} :=\n  {p}\n")
p=tree(rowparts,lambda l,r,_:f"Kihel.Certificate.Cover.join ({l}) ({r})",key=lambda t:t[2])
write(pre+"RowAll",["KihelGenerated."+t[1] for t in rowparts],f"theorem rowAll : Kihel.Certificate.Cover ({test} snapshot) 1 1000000 :=\n  {p}\n")
