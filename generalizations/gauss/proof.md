# Mission B — preuve et vérifications intermédiaires

Énoncé : pour n ≥ 1 et d ≥ 1, d | n, poser G(n,d) = ∏ (1 ≤ k ≤ n, gcd(k,d)=1) k. La liste visée des triplets (n,d,y) tels que G(n,d)+1=y² est (4,1,5), (4,2,2), (4,4,2), (5,1,11), (5,5,5), (6,2,4), (7,1,71). Les réductions générales, toutes les couvertures finies et l’assemblage final ont été vérifiés dans Lean.

## Radical et branches

Soit r=rad(d), alors r | n et G(n,d)=G(n,r). La factorisation en r blocs compte (n/r)φ(r) facteurs, ce qui donne G≥((n/r)φ(r))!, même si n a des facteurs premiers qui ne divisent pas r. Pour r impair composite, chaque bloc vaut R(r) modulo r. Le produit dans le groupe des unités vaut 1, via le théorème chinois et la parité des deux totients. Ainsi, dans une solution, 2 est carré modulo tous les p | r, d’où p≡±1 modulo 8.

Si r pair et r≠2, écrire r=2s avec s impair >1. Sur le bloc initial de longueur r, les paires k,r−k donnent 1 modulo 4, car r≡2 modulo 4. Dans un bloc translaté d’un multiple impair de r, chaque facteur impair change de signe modulo 4, mais il y a φ(r) facteurs, nombre pair. Chaque bloc vaut donc 1 modulo 4. Le carré demandé vaudrait 2 modulo 4, impossible.

Si r impair, 2^15 | G pour n≥32. Avec A=(y−1)/2 et B=A+1, on a G=4AB. Les étapes spectrales réutilisées sont celles de KihelHeight/KihelSpectral (la combinaison hexagonale q=13/4 des deux orientations). Pour p impair | G, le nombre de multiples p·k avec 1≤k≤j, k copremier avec r, permet les seuils j=(2,4,5,7,8,10,11,13,14); pour r composite admissible seul 7 peut gêner ces petits k. Le poids total est <.6446n et .069 log G < .6446n+21 pour n≥10^6. La minoration par (n/r)φ(r), avec le même contrôle du rapport φ(r)/r qu’en KihelTotient, donne .069 log G > .645n, sauf r=3 et n<6·10^6. Une amélioration exacte, vérifiée dans `odd_tight_bound`, réduit la charge de la
vérification finie. Pour r≠3 admissible, seuls les multiples d'un entier b≥5
peuvent manquer parmi les petits multiplicateurs : b=r pour r premier, b=7
pour r composite admissible. À j=⌊n/p⌋ on majore alors le coût par
err(j−⌊j/5⌋), en ne demandant que les 12 premiers multiplicateurs, car le
profil est constant dès l'ordre 10. Les coefficients entiers de période
2520 de `GaussOddProfile`, contrôlés par la même identité factorielle
que ci-dessous, donnent W<.588 n à partir de n=80 000. La même minoration
factorielle et les rapports φ(r)/r permettent ces seules branches
pour r≠3 : n<80 000, r=5 et n<150 000, ou r composite et n<350 000.
Pour r=3, on garde la borne n<6·10^6 et une récurrence dédiée.

## Écart 2 : r=2

Pour n=2m, G est le produit des 2i+1, 0≤i<m. Si G+1=y², y est pair et A=y−1, B=y+1 sont positifs, impairs, copremiers et vérifient AB=G. Appliquons l’inégalité globale hexagonale deux fois. Pour les deux orientations, choisir des entiers signés X,Y, Y−X=2, des racines x²=X, y₀²=Y, et le quotient z=(y₀+x)/(y₀−x). Aux p impairs, les deux facteurs sont des unités; les jets marqués coïncident avec ceux de l’écart 1, puisque 2 est une unité. À p=2, z=(X+Y)/2+xy₀ et son inverse vaut (X+Y)/2−xy₀. Les deux expressions sont intégrales et le produit vaut 1, donc v₂(z)=0. Le jet vaut au moins −2; la case inactive peut facturer −2. Les facteurs y₀±x ont produit 2 et sont intégraux, donc le cap de normalisation vaut 1/3. Ce calcul est vérifié par GapTwo.oriented_local, sans supposer les racines non ramifiées.

Après moyenne le score donne .23567(log A+log B) ≤ logHt(A,B,2)/3 + 14 + W + 3log 3 + 2log 2. Comme B≤3A, logHt ≤ (log A+log B+log 3)/2. D’où .069 log G < W+21.

Le profil spectral de perte err est .736,.472,.400,.328,.270,.230,.199,.173,.154,.138 (la dernière valeur est constante à partir de 10). Pour p impair, v_p(G) ≥ ⌈⌊n/p⌋/2⌉, via les multiples impairs de p. On utilise le majorant indépendant p suivant. Les 188 poids entiers a_d de profile.json sont supportés sur les diviseurs de P=360360 et vérifient ∑a_d(P/d)=0. E(j)=∑a_d⌊j/d⌋ est P-périodique. Lean vérifie via l’encodage géométrique binaire E(j)≥138000 pour 1≤j<P et les dix niveaux exacts aux 19 premiers indices. Ainsi 10^6 err(⌈j/2⌉)≤E(j)+138000·1_{j≥P}. Le terme de droite est non négatif, permettant de sommer sur les puissances premières avec Λ. La convolution factorielle donne ∑ Λ(q)E(⌊n/q⌋)=∑a_d log⌊n/d⌋!. Le terme principal est ≤631880n et l’écart ≤526000000(log n+1). Après division, le reste est ≤.138ψ(n/P)≤.138·5.4 n/P. Pour n≥250·10^6, on obtient W<.632 n. Aucun résultat de distribution des nombres premiers avec constante non formalisée n’est supposé.

Par comparaison terme à terme, (2m)!/G²=∏ (2i)/(2i−1)≤∏(2i+1)/(2i−1)=2m+1. La borne élémentaire de ∑log k donne .069 log G>.6326n−1 pour n≥250·10^6. Elle contredit W+21. D’où n<250·10^6, vérifié par double_bound.

## Couverture et relèvement

Le cas r=1 importe le théorème Brocard du paquet Palomar épinglé, pas une hypothèse. La couverture finie impaire filtre d'abord les radicaux composites :
leurs facteurs premiers doivent être ±1 modulo 8, comme ci-dessus.
Pour r premier et n pair, la formule des blocs et Wilson donnent également
G(n,r)≡1 (mod r), car n/r est pair; on peut donc appliquer le même filtre.
Pour r≠3, le vérificateur garde seulement les indices compatibles avec
`odd_tight_bound` et ces critères. Il contrôle une factorisation complète de n,
puis toutes les sous-listes nécessaires. Il reste 188 386 mots de certificat
(modulo q≡3 mod 4, avec le mot vierge au seul survivant (5,5)), au lieu
de plus de cinq millions dans la projection impaire brute. Le témoin q≡3 mod 4
est valide si D≠0 (mod q), a≠0 (mod q), et N+D(1+a²)=0 (mod q), où N,D sont
les deux produits d'inclusion-exclusion en puissances d et factorielles (n/d)!.
Le cas r=3 est vérifié indépendamment de n=3 à n<6·10^6, via deux
chaînes contiguës et la récurrence G(3(k+1),3)=G(3k,3)(3k+1)(3k+2).
Pour r=2 la récurrence est G(2(m+1),2)=G(2m,2)(2m+1). Le filtre exact modulo
4096 se répète avec période 2048 en m; le vérificateur de sauts n'omet que les
classes que ce filtre exclut. Le résidu carré zéro est toujours gardé. Chaque certificat contient un contrôle des transitions et n’utilise que la vérification par le noyau, jamais native_decide.

Chaque d d’origine est ensuite repris. À n=4 et r=2, ce sont d=2 et d=4, pas un cas fusionné. Les cas r=5, n=5 et r=2, n=6 ne laissent respectivement que d=5 et d=2. L’injectivité du carré sur ℕ fixe la racine; la réciproque est un calcul exact sur les sept triplets.
