// Relecture indépendante: ne calcule aucun signe de Möbius.
// Relation utilisée en regroupant les k<=n par pgcd(k,n):
// n! = prod_{d|n} d^phi(n/d)*R(n/d).
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

constexpr int N = 1000000, K = 32;
using U = uint64_t;
void need(bool x, const char* s) {if (!x) throw std::runtime_error(s);}
U power(U a, U k, U p) {
  if (!k) return 1;
  U y = power(a,k/2,p);
  return ((y*y)%p)*((k&1)?a:1)%p;
}
uint32_t get(std::istream &in) {
  uint32_t x = 0;
  for (int j=0;j<4;++j) {
    int b = in.get(); need(b!=EOF,"certificat tronqué");
    x += uint32_t(b)<<(j*8);
  }
  return x;
}
int main(int argc, char** argv) {
  need(argc==2,"usage: verify certificate.bin");
  std::vector<int> primes, lp(N+4096), phi(N);
  phi[1] = 1;
  for (int n=2; n<int(lp.size()); ++n) {
    if (!lp[n]) {lp[n]=n; primes.push_back(n); if(n<N) phi[n]=n-1;}
    for (int p:primes) {
      if (p>lp[n] || 1LL*n*p>=int(lp.size())) break;
      lp[n*p]=p;
      if(n*p<N) phi[n*p]=phi[n]*(p==lp[n]?p:p-1);
    }
  }
  std::vector<int> qlist;
  for (int q : primes) if (q>N && q%4==3 && qlist.size()<K) qlist.push_back(q);
  need(qlist.size()==K,"table de nombres premiers incomplète");
  std::ifstream in(argv[1], std::ios::binary);
  need(bool(in),"fichier introuvable");
  std::vector<std::vector<std::pair<int,uint32_t>>> rows(K);
  std::vector<int> zeros;
  for (int n=1;n<N;++n) {
    auto w=get(in);
    if (!w) zeros.push_back(n);
    else {
      --w;
      auto i=w%32, a=w/32;
      need(i<qlist.size() && a>0 && a<unsigned(qlist[i]),"témoin hors bornes");
      rows[i].emplace_back(n,a);
    }
  }
  need(in.get()==EOF && in.eof(),"données surnuméraires");
  need(zeros==std::vector<int>{4,5},"survivants inattendus");
  auto direct = [](int n, int q) {
    U r=1;
    for (int k=1;k<=n;++k) if (std::gcd(k,n)==1) r=(r*k)%q;
    return r;
  };
  need(direct(4,100)==3 && direct(5,100)==24,"le calcul direct des deux petits cas échoue");
  unsigned count=0;
  for (int i=0;i<K;++i) {
    if (rows[i].empty()) continue;
    U q=qlist[i];
    std::vector<uint32_t> f(N), r(N);
    f[0]=r[1]=1;
    for (int n=1;n<N;++n) f[n]=U(f[n-1])*n%q;
    auto gauss = [&](auto&& self,int n)->U {
      if (r[n]) return r[n];
      std::vector<int> divisors{1};
      for (int m=n;m>1;) {
        int p=lp[m], t=1, len=static_cast<int>(divisors.size());
        do {
          t*=p; m/=p;
          for (int j=0;j<len;++j) divisors.push_back(divisors[j]*t);
        } while (m%p==0);
      }
      U a=1;
      for (int d:divisors) if(d!=n) a=a*power(n/d,phi[d],q)%q*self(self,d)%q;
      need(a>0,"dénominateur non inversible");
      r[n]=f[n]*power(a,q-2,q)%q;
      return r[n];
    };
    for (int n=1;n<=1000;++n)
      need(gauss(gauss,n)==direct(n,q),"désaccord entre deux calculs directs");
    for (auto [n,a]:rows[i]) {
      if ((gauss(gauss,n)+1+U(a)*a)%q!=0) {
        std::cerr << "témoin erroné n=" << n << " q=" << q << " a=" << a << "\n";
        return 2;
      }
      ++count;
    }
    std::cout << "q[" << i << "]=" << q << " témoins=" << rows[i].size() << "\n";
  }
  need(count==N-3,"intervalle mal couvert");
  std::cout << "Couverture intégrale: " << count << " exclusions, exactement (4,2) et (5,5).\n";
}

