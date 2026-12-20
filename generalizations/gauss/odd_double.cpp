// Generate or independently verify the deterministic odd-double-factorial certificate.
// Using exact uint64 arithmetic; Barrett multiplication is just a faster remainder.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using U = uint64_t;
using W = unsigned __int128;
constexpr unsigned Q = 32, D = 4096, PER = D/2, L = 4096;

bool isprime(U n) {
  if (n<2 || n%2==0) return n==2;
  for (U d=3;d*d<=n;d+=2) if (n%d==0) return false;
  return true;
}
struct Prime {
  U q, inv;
  Prime(U p=3): q(p), inv(U((W(1)<<64)/p)) {}
  U rem(U x) const {
    U t = U((W(x)*inv)>>64), r=x-t*q;
    if (r>=q) r-=q;
    return r;
  }
  U pow(U a,U e) const {
    U r=1;
    while(e) {
      if(e&1) r=rem(r*a);
      a=rem(a*a); e>>=1;
    }
    return r;
  }
};
void write(std::ostream& f,U a,unsigned bytes) {
  for(unsigned j=0;j<bytes;j++) { f.put(char(a&255)); a>>=8; }
  assert(a==0 && f);
}
U read(std::istream &f,unsigned bytes) {
  U x=0;
  for(unsigned j=0;j<bytes;j++) {
    int b=f.get();
    if(b<0) { std::cerr<<"truncated\n"; std::exit(2); }
    x|=U(unsigned(b))<<(8*j);
  }
  return x;
}
int main(int argc,char**argv){
  if(argc!=4 || (std::string(argv[1])!="generate" && std::string(argv[1])!="verify")) {
    std::cerr<<"usage: odd-double (generate|verify) bound outfile\n";
    return 2;
  }
  bool verify=std::string(argv[1])=="verify";
  U nlimit=std::stoull(argv[2]);
  assert(nlimit>=8 && nlimit<=1000000000);
  U limit=(nlimit+1)/2;
  std::array<Prime,Q> primes;
  std::array<U,Q> r;
  U p=nlimit+(3+4-nlimit%4)%4;
  if(p<=nlimit) p+=4;
  for(unsigned i=0;i<Q;i++) {
    while(!isprime(p)) p+=4;
    primes[i]=Prime(p); r[i]=1; p+=4;
  }
  std::ofstream out;
  std::ifstream in;
  if(verify) in.open(argv[3],std::ios::binary);
  else out.open(argv[3],std::ios::binary);
  auto bind=[&](U x,unsigned n) {
    if(verify) {
      if(read(in,n)!=x) { std::cerr<<"invalid transition or metadata\n"; std::exit(1); }
    } else write(out,x,n);
  };
  bind(0x47443233,4); bind(nlimit,4); bind(Q,4); bind(L,4);
  for(auto p0:primes) bind(p0.q,4);
  std::array<bool,D> square{};
  for(U y=0;y<D;y++) square[(y*y)%D]=true;
  // Precompute a small proved periodic candidate filter.
  std::array<bool,PER> allowed{};
  U x=1;
  for(U i=0;i<PER;i++){
    allowed[i]=square[(x+1)%D];
    x=x*(2*i+1)%D;
  }
  assert(x==1);
  U dyadic=0,cases=0,witnesses=0,blocks=0;
  unsigned maxindex=0;
  for(U i=0;i<limit;i++) {
    if(i%L==0) {
      bind(i,4);
      for(U v:r) bind(v,4);
      blocks++;
    }
    if(allowed[i%PER]){
      ++dyadic;
      if(i!=2 && i!=3) {
        ++cases;
        if(verify){
          U word=read(in,5), j=word%Q, a=word/Q;
          U mod=primes[j].q;
          if(a==0 || a>=mod || (r[j]+1+a*a)%mod !=0) {
            std::cerr<<"bad witness at n="<<2*i<<" index="<<j<<"\n";
            return 1;
          }
          maxindex=std::max(maxindex,unsigned(j));
        } else {
          bool found=false;
          for(unsigned j=0;j<Q;j++) {
            const Prime& q=primes[j];
            if(r[j]+1==q.q) continue;  // A zero square is not a witness.
            U neg=q.q-1-r[j];
            U a=q.pow(neg,(q.q+1)/4);
            if(a>0 && q.rem(a*a)==neg) {
              write(out,a*Q+j,5);
              found=true; maxindex=std::max(maxindex,j); break;
            }
          }
          if(!found) {
            std::cerr<<"unresolved n="<<2*i<<"\n";
            return 1;
          }
        }
        ++witnesses;
      }
    }
    for(unsigned j=0;j<Q;j++) {
      if(verify) r[j]=r[j]*(2*i+1)%primes[j].q;
      else r[j]=primes[j].rem(r[j]*(2*i+1));
    }
  }
  bind(limit,4);
  for(U v:r) bind(v,4);
  if(verify && in.get()!=EOF) { std::cerr<<"trailing bytes\n"; return 1; }
  if(!verify) { out.flush(); assert(out); }
  std::cout<<"checked n even 2 <= n < "<<nlimit
           <<"; dyadic rows="<<dyadic<<"; accepted survivors n=4,6"
           <<"; rejected="<<witnesses<<"; blocks="<<blocks<<"; largest prime index="<<maxindex
           <<"; interval complete externally\n";
  assert(cases==witnesses && dyadic==witnesses+2);
}
