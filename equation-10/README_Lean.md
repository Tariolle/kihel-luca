# Équation (10) de Kihel–Luca : replay Lean

Le produit est **celui des entiers premiers à n**, pas celui des entiers
qui ne divisent pas n (équation (9)). Le paramètre n est positif. L’interface
publique dans `lean-app/KihelLuca10.lean` s’appelle `KihelLuca.equation10` :

```lean
theorem equation10 (n y : ℕ) (hn : 0 < n) :
    reducedResidueProduct n + 1 = y^2 ↔
      (n = 4 ∧ y = 2) ∨ (n = 5 ∧ y = 5)
```

Sous Linux, avec Python ≥ 3.11, un compilateur C++17, Git et Elan installés :

```sh
bash replay10.sh
```

Séquence exécutée réellement : compilation directe des sources épinglées
avec Lean 4.36 et le cache officiel Mathlib, puis import de contrôle dans
`CheckKihelLuca10.lean`. Le script Lake ci-dessus est une recette de replay
non réexécutée intégralement ; voir `verification_lean.txt` pour la trace.

Le script travaille dans un répertoire temporaire, récupère exactement le
snapshot Palomar `064826230832ae3fdbad50cc0b242df1a528839b` du dépôt
Brocard public de référence, et ne modifie aucun dépôt distant. Il emploie
Lean `v4.36.0` et Mathlib `v4.36.0`
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) et vérifie l’empreinte du
certificat avant de générer les sources. Le certificat n'est pas dans Git :
le script le régénère avec `generate.cpp` et vérifie son SHA-256. Aucune source générée volumineuse,
aucun cache de compilation et aucun secret n’est livré avec ce paquet.

La preuve de la borne est dans `KihelBound.lean`. Elle importe
l’inégalité spectrale effectivement démontrée par la preuve OpenAI
épinglée, et ne suppose ni ABC ni la conclusion du théorème de Beal.
La variante Lean utilise la fonction de Chebyshev ψ, des bornes
élémentaires, et deux témoins séparés pour 3^13 et 3^14 qui ne sont pas
nécessaires dans la version papier fondée sur Rosser–Schoenfeld.

Le générateur lit le certificat original de 999 999 mots uint32
(little-endian, n=1…999999), zéro pour n=4,5, et sinon
`1 + 32*a + index_du_premier`. Les fichiers Lean de données ne sont
pas une hypothèse : le noyau vérifie les transitions du tableau de
factorielle et les 123 blocs de couverture. Le test rapide ne refait
l’inclusion-exclusion que pour les cas où elle est nécessaire. Le noyau
prouve les deux raccourcis : rejet de certains composites par le
critère du théorème 6, et utilisation de (p−1)! pour un p premier.

La preuve papier, la veille et le vérificateur indépendant C++ sont
dans ce dossier : [`preuve.md`](preuve.md), [`priorite.md`](priorite.md)
et [`verify.cpp`](verify.cpp). Ce replayer n’exécute aucun appel de
publication ni aucun envoi à Palomar ; c’est une vérification locale.

