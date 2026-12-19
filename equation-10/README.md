# Vérification locale privée

Le dossier traite uniquement de l'équation (10) de Kihel–Luca. Le calcul se lance ainsi (Linux, C++17 et Python 3, aucun paquet externe) :

~~~sh
python3 check_constants.py
c++ -O3 -std=c++17 -Wall -Wextra -Werror generate.cpp -o generate
c++ -O3 -std=c++17 -Wall -Wextra -Werror verify.cpp -o verify
./generate certificate.bin
./verify certificate.bin
sha256sum certificate.bin
~~~

Le certificat attendu est de 3 999 996 octets, SHA-256
542931eedbbbbeb7b804ea2b875085d6a8b788840674bf1bdc8f125de8c63671.
Chaque mot unsigned 32-bit little endian correspond à \(n=1,2,\ldots,999999\); 0 désigne un survivant. Sinon soustraire 1; les 5 bits de poids faible indexent la liste des 32 premiers \(q>10^6\), \(q\equiv3\bmod4\), et les bits restants valent le témoin \(a\).
Le générateur et le vérificateur contrôlent de manière indépendante les deux formules de la preuve. Ils ne partagent ni routine de factorisation, ni test de primalité, ni code d'évaluation de \(R(n)\) modulo \(q\). Ce document décrit le calcul externe, pas la vérification Lean du théorème. Pour cette dernière, voir [`README_Lean.md`](README_Lean.md).

Le certificat n'est pas stocké dans Git. Le générateur ci-dessus le produit octet pour octet ; sa régénération et sa vérification C++ ont été rejouées indépendamment. Le wrapper Lean le régénère automatiquement si `certificate.bin.gz` n'est pas fourni.

