import argparse, hashlib, math, struct
from array import array
from pathlib import Path
M=1006759336133043655779547149156438935036978097107934369798609631967457694174354925505846639412049633527695358089507957498218666457689
DIGEST='7bc51abc42ab766f62066090889ff3f1c40548082c1bfa47e07da293604eb727'
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('certificate',type=Path); ap.add_argument('lo',type=int); ap.add_argument('hi',type=int)
    ap.add_argument('--chunk',type=int,default=64); ap.add_argument('--inline',action='store_true')
    a=ap.parse_args(); lo,hi=a.lo,a.hi
    assert 8<=lo<hi<=1000000 and 1<=a.chunk<=256
    raw=a.certificate.read_bytes()
    assert len(raw)==4*999999 and hashlib.sha256(raw).hexdigest()==DIGEST
    spf=array('I',range(hi))
    for p in range(2,math.isqrt(hi-1)+1):
        if spf[p]==p:
            for n in range(p*p,hi,p):
                if spf[n]==n: spf[n]=p
    def encode(n):
        low=struct.unpack_from('<I',raw,4*(n-1))[0]
        assert low>>5 and (low&31)<22
        x=n; fp=j=0
        while x>1:
            p=spf[x]; e=0
            while x%p==0: x//=p; e+=1
            assert e<32 and p<2**20 and j<7
            fp|=((p<<5)|e)<<(25*j); j+=1
        return low|(fp<<32)
    if not a.inline: print('import KihelLuca9PackedPilot')
    print('namespace KihelLuca9.Replay\nopen KihelLuca9.Packed Kihel.Certificate.StatefulWide\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192')
    state=1
    for n in range(2,lo+1): state=state*n%M
    first=state; rows=[]
    for start in range(lo,hi,a.chunk):
        stop=min(hi,start+a.chunk); before=state; packed=0
        for n in range(start,stop):
            packed|=encode(n)<<(256*(n-start)); state=state*(n+1)%M
        name=f'c{start}'; rows.append(name)
        print(f'theorem {name} : Cover testFactors step {start} {stop} {before} {state} :=\n  .chunk {start} {stop-start} {before} {packed:#x} {state} (by decide +kernel)')
    def join(names):
        if len(names)==1: return names[0]
        i=len(names)//2
        return f'(.join {join(names[:i])} {join(names[i:])})'
    print(f'theorem cover_{lo}_{hi} : Cover testFactors step {lo} {hi} {first} {state} :=\n  {join(rows)}')
    print(f'#print axioms cover_{lo}_{hi}\nend KihelLuca9.Replay')
if __name__=='__main__': main()
