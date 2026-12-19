// Génère un témoin de non-résidu pour chaque n<1 000 000, sauf les solutions.
// C++17; sortie binaire uint32 little endian, un mot par n=1,...,999999.
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int N = 1000000, K = 32;
using U = uint64_t;
U powmod(U a, U e, U q) {
  U b = 1;
  for (; e; e >>= 1, a = a*a % q) if (e & 1) b = b*a % q;
  return b;
}
bool prime_trial(int d) {
  if (d < 2) return false;
  for (int j = 2; 1LL*j*j <= d; ++j) if (d % j == 0) return false;
  return true;
}
void put32(std::ostream& out, uint32_t v) {
  for (unsigned j = 0; j < 4; ++j) out.put(static_cast<char>((v >> (8*j)) & 255));
}
int main(int argc, char** argv) {
  if (argc != 2) throw std::runtime_error("usage: generate certificate.bin");
  std::vector<int> spf(N), qlist;
  for (int p = 2; p < N; ++p) if (!spf[p])
    for (int n = p; n < N; n += p) if (!spf[n]) spf[n] = p;
  for (int q = N + 3; qlist.size() < K; q += 4) if (prime_trial(q)) qlist.push_back(q);
  std::vector<uint32_t> cert(N), fac(N), ifac(N), inv(N);
  std::vector<int> live;
  for (int n = 1; n < N; ++n) live.push_back(n);
  for (int i = 0; i < K; ++i) {
    U q = qlist[i];
    fac[0] = ifac[0] = inv[1] = 1;
    for (int n = 2; n < N; ++n) inv[n] = q - (q/n)*inv[q%n] % q;
    for (int n = 1; n < N; ++n) {
      fac[n] = U(fac[n-1])*n % q;
      ifac[n] = U(ifac[n-1])*inv[n] % q;
    }
    std::vector<int> kept;
    for (int n : live) {
      // d ranges over squarefree divisors; sign is (-1)^popcount(subset).
      std::vector<std::pair<int,bool>> ds{{1,true}};
      for (int m = n; m > 1;) {
        const int p = spf[m];
        for (std::size_t j = 0, l = ds.size(); j < l; ++j)
          ds.emplace_back(ds[j].first*p, !ds[j].second);
        do m /= p; while (m % p == 0);
      }
      U v = 1;
      for (auto [d,plus] : ds) {
        const int m = n / d;
        const U z = plus ? fac[m]*powmod(d,m,q)%q
                         : ifac[m]*powmod(inv[d],m,q)%q;
        v = v*z % q;
      }
      const U z = q-1-v, a = powmod(z,(q+1)/4,q);
      if (a && a*a%q == z) cert[n] = 1 + (uint32_t(a) << 5) + i;
      else kept.push_back(n);
    }
    live.swap(kept);
    std::cout << "q[" << i << "]=" << q << " restants=" << live.size() << "\n";
    if (live == std::vector<int>{4,5}) break;
  }
  std::cout << "survivants";
  for (int n : live) std::cout << " " << n;
  std::cout << "\n";
  if (live != std::vector<int>{4,5}) return 1;
  std::ofstream out(argv[1], std::ios::binary);
  if (!out) throw std::runtime_error("impossible d'écrire le certificat");
  for (int n = 1; n < N; ++n) put32(out, cert[n]);
  if (!out) throw std::runtime_error("écriture tronquée");
}

