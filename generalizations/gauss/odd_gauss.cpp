// Generate / verify the odd, nontrivial, squarefree radical certificate.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>
using U=uint64_t;
using W=unsigned __int128;
constexpr unsigned Q=32, LIMIT=1000000, EXTRA=6000000;
bool isprime(U n) {
  if(n<2 || n%2==0)return n==2;
  for(U i=3;i*i<=n;i+=2)if(n%i==0)return false;
  return true;
}
struct Prime{
  U q, inv;
  Prime(U p=3):q(p),inv(U((W(1)<<64)/p)){}
  U rem(U x) const {
    U u=x-U((W(x)*inv)>>64)*q;
    return u>=q?u-q:u;
  }
  U pow(U a,U e)const{
    U w=1;a=rem(a);
    while(e){if(e&1)w=rem(w*a);a=rem(a*a);e>>=1;}
    return w;
  }
};
void write(std::ostream& f,U a,unsigned bytes) {
  for(unsigned j=0;j<bytes;j++){f.put(char(a&255));a>>=8;}
  assert(a==0 && f);
}
U read(std::istream &f,unsigned bytes) {
  U x=0;
  for(unsigned j=0;j<bytes;j++){
    int b=f.get();
    if(b<0){std::cerr<<"truncated\n";std::exit(2);}
    x|=U(unsigned(b))<<(8*j);
  }
  return x;
}
int main(int argc,char**argv){
  if(argc!=4 || (std::string(argv[1])!="generate" && std::string(argv[1])!="verify")){
    std::cerr<<"usage: odd-gauss (generate|verify) bound outfile\n";
    return 2;
  }
  unsigned bound=std::stoul(argv[2]);
  assert(bound>=8&&bound<=LIMIT);
  unsigned extra=bound==LIMIT?EXTRA:bound;
  bool verify=std::string(argv[1])=="verify";
  std::ofstream out;
  std::ifstream in;
  if(verify)in.open(argv[3],std::ios::binary);
  else out.open(argv[3],std::ios::binary);
  auto bind=[&](U x,unsigned n) {
    if(verify){
      if(read(in,n)!=x){std::cerr<<"invalid metadata\n";std::exit(1);}
    } else write(out,x,n);
  };
  std::array<Prime,Q> qs;
  U q=extra+(3+4-extra%4)%4;
  for(unsigned i=0;i<Q;i++){
    while(!isprime(q))q+=4;
    qs[i]=Prime(q);q+=4;
  }
  bind(0x47413133,4);bind(bound,4);bind(extra,4);bind(Q,4);
  for(auto p:qs)bind(p.q,4);
  std::vector<std::vector<uint32_t>> fac(Q,std::vector<uint32_t>(bound));
  for(unsigned j=0;j<Q;j++){
    fac[j][0]=1;
    for(unsigned i=1;i<bound;i++){
      U x=U(fac[j][i-1])*i;
      fac[j][i]=verify?x%qs[j].q:qs[j].rem(x);
    }
  }
  std::vector<unsigned> spf(bound);
  std::iota(spf.begin(),spf.end(),0);
  for(unsigned i=2;i*i<bound;i++)if(spf[i]==i)
    for(unsigned j=i*i;j<bound;j+=i)if(spf[j]==j)spf[j]=i;
  std::array<U,Q> r3{};
  r3.fill(1);
  unsigned last3=0;
  auto advance3=[&](unsigned t){
    while(last3<t){
      for(unsigned j=0;j<Q;j++){
        U z=qs[j].rem(r3[j]*(3*last3+1));
        r3[j]=qs[j].rem(z*(3*last3+2));
      }
      last3++;
    }
  };
  // Independently replay the prime-by-prime deletion identity:
  // H(n,pe) p^(n/(pe) phi(e)) H(n/p,e) = H(n,e).
  auto gauss=[&](auto&& self,unsigned j,unsigned n,const std::vector<unsigned>& ps,
                 unsigned set)->U{
    if(set==0)return fac[j][n];
    unsigned b=__builtin_ctz(set);
    unsigned p=ps[b], rem=set^(1u<<b), count=n/p;
    assert(n%p==0);
    for(unsigned k=0;k<ps.size();k++)if(rem&(1u<<k))count=count/ps[k]*(ps[k]-1);
    const auto& q0=qs[j];
    U a=self(self,j,n,ps,rem), h=self(self,j,n/p,ps,rem);
    U den=(h*q0.pow(p,count))%q0.q;
    return (a*q0.pow(den,q0.q-2))%q0.q;
  };
  auto byMobius=[&](unsigned j,unsigned n,const std::vector<unsigned>& ds,unsigned set){
    const auto& q0=qs[j]; U a=1,b=1;
    unsigned sub=set;
    while(true){
      unsigned d=ds[sub];assert(d>0 && n%d==0);
      U z=q0.rem(U(fac[j][n/d])*q0.pow(d,n/d));
      if(__builtin_popcount(sub)%2)a=q0.rem(a*z);else b=q0.rem(b*z);
      if(sub==0)break;
      sub=(sub-1)&set;
    }
    return q0.rem(b*q0.pow(a,q0.q-2));
  };
  U cases=0,witnesses=0,r3witnesses=0;
  unsigned top=0;
  auto row=[&](unsigned n, unsigned r, auto&& residue, bool special){
    cases++;
    if(n==5&&r==5){bind(0,4);return;}
    if(verify){
      U w=read(in,4);
      if(w==0){std::cerr<<"missing witness at "<<n<<","<<r<<"\n";std::exit(1);}
      unsigned i=(w-1)%Q;U a=(w-1)/Q,p=qs[i].q;
      if(a==0 || a>=p || (residue(i)+1+a*a)%p!=0){
        std::cerr<<"bad witness at "<<n<<","<<r<<"\n";std::exit(1);}
      top=std::max(top,i);
    }else{
      bool found=false;
      for(unsigned j=0;j<Q;j++){
        const auto& q0=qs[j];U x=residue(j);
        if(x+1==q0.q)continue;
        U neg=q0.q-1-x,a=q0.pow(neg,(q0.q+1)/4);
        if(a>0 && q0.rem(a*a)==neg){
          write(out,1+a*Q+j,4);found=true;top=std::max(top,j);break;
        }
      }
      if(!found){std::cerr<<"unresolved "<<n<<","<<r<<"\n";std::exit(1);}
    }
    witnesses++;r3witnesses+=special;
  };
  for(unsigned n=1;n<bound;n++){
    unsigned t=n;
    std::vector<unsigned> ps, fs;
    while(t>1){
      unsigned p=spf[t];fs.push_back(p);t/=p;
      if((p&1)&&(ps.empty()||ps.back()!=p))ps.push_back(p);
    }
    bind(fs.size(),1);
    for(unsigned p:fs)bind(p,3);
    std::vector<unsigned> ds(1u<<ps.size(),1);
    for(unsigned i=1;i<ds.size();i++)ds[i]=ds[i&(i-1)]*ps[__builtin_ctz(i)];
    for(unsigned set=1;set<ds.size();set++){
      row(n,ds[set],[&](unsigned i){
        return verify?gauss(gauss,i,n,ps,set):byMobius(i,n,ds,set);
      },false);
    }
  }
  for(unsigned k=(bound+2)/3; 3*k<extra;k++){
    advance3(k);
    row(3*k,3,[&](unsigned i){return r3[i];},true);
  }
  if(verify && in.get()!=EOF){std::cerr<<"trailing bytes\n";return 1;}
  if(!verify){out.flush();assert(out);}
  std::cout<<"checked all odd squarefree r>1 dividing n, 1<=n<"<<bound
           <<"; plus r=3 for "<<bound<<"<=n<"<<extra
           <<"; total "<<cases<<"; obstructions "<<witnesses
           <<"; extra r=3 witnesses "<<r3witnesses<<"; max prime index "<<top
           <<"; only (5,5) survives\n";
}
