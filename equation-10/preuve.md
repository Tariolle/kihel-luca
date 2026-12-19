# Équation (10) de Kihel–Luca — preuve et vérifications

**Résultat.** Pour \(n,y\) entiers strictement positifs, posons
\[
 R(n)=\prod_{\substack{1\le k\le n\\(k,n)=1}} k.
\]
L'égalité \(R(n)+1=y^2\) est vraie si et seulement si \((n,y)=(4,2)\) ou \((5,5)\). Pour les racines entières signées, les opposées s'ajoutent. Aucune hypothèse abc, de Beal ou de Riemann n'est utilisée.

Lean a vérifié le théorème complet [`KihelLuca.equation10`](lean-app/KihelLuca10.lean), y compris le calcul fini. La [preuve formelle](README_Lean.md) utilise des bornes élémentaires sur \(\psi\) et traite séparément \(3^{13}\) et \(3^{14}\). La démonstration ci-dessous utilise les bornes de Rosser et Schoenfeld sur \(\theta\) et deux programmes indépendants pour le calcul fini. Voir le [journal de vérification Lean](verification_lean.txt).

## 1. Réductions

\(R(1),\ldots,R(5)=1,1,2,3,24\). Pour \(n>2\), \(k\mapsto n-k\) est une involution sans point fixe sur ses \(\varphi(n)\) unités. Si \(n\equiv2\bmod4\), chaque paire est composée d'impairs égaux modulo 4 et donne \(1\bmod4\). Si \(4\mid n\), chaque paire donne \(-1\bmod4\). Pour \(n=2^a m>4\), \(a\ge2\), \(m\) impair, on a \(4\mid\varphi(n)=2^{a-1}\varphi(m)\) : c'est immédiat si \(a\ge3\), et si \(a=2\), \(m>1\) donc \(\varphi(m)\) est paire. Ainsi tout \(n>4\) pair donne \(R(n)+1\equiv2\bmod4\), non carré.

Si \(n\) est impair et a au moins deux facteurs premiers distincts, le produit des unités est \(1\bmod n\) : les éléments distincts de leur inverse se neutralisent par paires; dans les \(2^{\omega(n)}\) éléments restants, le CRT donne des signes indépendants \(\pm1\) modulo chaque puissance première impaire, chacun avec une fréquence paire. Une solution force \(y^2\equiv2\bmod q\) pour chaque premier \(q\mid n\); la loi supplémentaire de réciprocité quadratique donne \(q\equiv\pm1\bmod8\). C'est le contenu de [Kihel–Luca, théorème 6, p. 362][KL] dans la branche impaire. Il reste les puissances premières impaires, dont les puissances de 3, et les indices dont tous les premiers divisants sont \(\pm1\bmod8\). Si \(n=p\) est premier, \(R(n)=(p-1)!\); la classification de Brocard donne aussi \(p=5\), mais on n'a pas besoin de cette classification pour la preuve ci-dessous.

Pour \(n\ge10^6\) impair, \(2\) et \(4\) contribuent à \(R(n)\), donc \(y\) est impair et
\[
 X=(y-1)/2,\quad Y=(y+1)/2,\quad Y-X=1,\quad P=XY=R(n)/4.
\]
En particulier \(X,Y\) sont strictement positifs et copremiers. Les puissances \(2,4,8,16,32\) sont des unités; leur contribution donne \(v_2(P)\ge13\).

## 2. Borne spectrale pour deux entiers consécutifs

On utilise la spécialisation de degré six de l'inégalité cyclique, sur la forme hexagonale, la révision OpenAI Math [d8a83e95f2784780115951f4e26343f0de305676][OAI]. L'application emploie la formulation de [Hotta, §§2–4][Hotta] (en particulier proposition 4.2). Voici les hypothèses, les gains et le contrôle numériques utilisés; ils ne supposent aucune multiplicité positive en 3.

Soit \(q=13/4\) ici un paramètre **réel**, indépendant du premier \(p\). Pour un couple orienté \(B,C\) avec \(\{B,C\}=\{X,Y\}\), prendre \(\alpha=\sqrt C+\sqrt B\), \(\beta=\sqrt C-\sqrt B\) et \(z=\alpha/\beta\). Les deux racines sont algébriques entières, \(\alpha\beta=C-B=\pm1\), donc \(\alpha,\beta\) sont des unités à toutes les places finies. L'ensemble \(\{z,z^{-1}\}\) a deux éléments et est stable sous conjugaison et inversion; ils sont distincts et évitent \(0,\pm1\) puisque \(B,C>0\). Ceci vérifie aussi la condition de stabilité après conjugaison de la racine cubique de l'unité utilisée par la forme hexagonale. La famille des plafonds pour le minimum des deux valuations est identiquement nulle. Écrire \(H=\log Y\). À toute place complexe, les deux racines ont des signes réels indépendants; \(|\alpha|+|\beta|=2\sqrt{Y}\) et donc \(\log(|\alpha|^{2/3}+|\beta|^{2/3})\le H/3+\log2\). On peut prendre la borne archimédienne \(H/3+10\), qui vérifie également le seuil global \(9\).

Notons \(J(t;s,t_1)\) la borne \(v_p(t)\ge s,\ v_p(Dt)\ge t_1\) pour chaque jet de l'inégalité cyclique (normalisation \(v_p(p)=1\)), \(J^=\) lorsque la première est exacte. Comme dans [Tariolle, lemme 3, équation (5)][Tariolle], pour \(m=v_p(P)>0\) l'identité \(z-1=2\sqrt B/\beta\) (si \(p\mid B\)) ou \(z+1=2\sqrt C/\beta\) (si \(p\mid C\)) donne \(J(z-\epsilon_j;m/2,m/2-1)\) avec \(\epsilon_0=1,\epsilon_1=-1\). En effet, pour un entier non nul \(a\), les règles de jet appliquées à \(a=p^{v_p(a)}u\) donnent une perte différentielle \(\max(0,v_p(a)-v_p(Da))\le1\) (et zéro si \(p\nmid a\)). Une racine carrée ajoute au plus \(v_p(2)\), le dénominateur unité conserve au plus \(1+v_p(2)\) et le facteur 2 au numérateur compense \(v_p(2)\). Ces règles donnent aussi \(J^=(z;0,-1)\) si \(p\ne2\), indépendamment de \(m\), et \(J^=(z;0,0)\) si \(p\nmid 2P\). Par exemple cette dernière assertion suit en appliquant les règles d'extraction à deux racines carrées d'unités en caractéristique résiduelle impaire, puis la règle pour le quotient. Les calculs valent pour tout plongement de la clôture algébrique dans la clôture \(p\)-adique.

Pour \(p\ne3\) et \(m>0\), les clauses « light » et « active » de l'inégalité, évaluées au signe \(j\), admettent respectivement
\[
 G_j(1)=-1/2,\quad G_j(2)=0;\qquad
 G_j(m)=\frac{2}{q-1}\bigl(\sqrt{r_j d(2c-d)}-c\bigr)\quad(m\ge3),
\]
\[
 r_0=q(3/4)^{1/4},\quad r_1=q(1/12)^{1/4},\quad
 d=m/2-1,\quad c=\min(m/2,(1+r_j)d/2)
 \quad(3\le m\le10).
\]
Pour \(m>10\), ajouter \((m-10)/2\) aux deux paramètres \(c,d\) pris en \(m=10\) et employer la même fonction de gain. Ces choix satisfont \(0\le d\le c\le m/2\), \(d\le m/2-1\); le seuil sur \(s=m/2\) est \(0<s\) à ce premier. À \(p=2\) les mêmes clauses sont applicables : le premier sauvage de la forme hexagonale est **3**, pas 2; 2 n'a demandé que la compensation du jet ci-dessus. L'inégalité \(\sqrt{(a+h)(b+h)}\ge\sqrt{ab}+h\) pour \(a,b,h\ge0\) donne le taux de croissance \(\lambda_j=(\sqrt{r_j}-1)/(q-1)\) pour \(m\ge10\).

Poser \(E(0)=0\), et utiliser la ligne suivante, constante à \(E(10)\) au-delà de 10 :
\[
 1000E(m),\quad m=1,\dots,10:
 \quad736,\ 472,\ 400,\ 328,\ 270,\ 230,\ 199,\ 173,\ 154,\ 138.
\]
Pour chaque \(m\ge1\),
\[
 \tfrac12(G_0(m)+G_1(m))\ge .23567\,m-E(m).
\]
Le script joint vérifie les dix inégalités en rationnels (minorants de \(r_j\) vérifiés par la quatrième puissance, puis racines minorées par racine carrée entière après mise à l'échelle). Il vérifie aussi \((\lambda_0+\lambda_1)/2>.23567\) pour la prolongation. Pour la vérification des dix inégalités, il suffit d'utiliser le \(c\) construit avec le minorant rationnel de \(r_j\) : il est admissible, et pour \(c,d\) fixés le gain croît avec \(r_j\).

**Premier 3.** Si \(m\ge5\), alors \(m/2>3/2\) et les deux profondeurs permettent \(c=d=(m-5)/2\), d'où \(G_j^{(3)}(m)\ge(m-5)\lambda_j\) (on abandonne l'éventuel gain additionnel du drapeau court). Si \(0\le m\le4\), appliquer la clause inactive avec \(J^=(z;0,-1)\) et obtenir le gain \(-3/2\) dans les deux orientations. Dans tous les cas, la moyenne au premier 3 est au moins \(.23567\,m-E(m)-3\). En particulier cette étape couvre \(m=0\) lorsque \(n=3^a\). On pourrait améliorer cette pénalité grâce au jet intégral, mais on ne l'utilise pas. Si \(p\nmid 6P\) le jet intégral permet le gain nul, donc le support des gains est fini; \(2\mid P\) ici.

Dans les deux applications globales, le terme additionnel est
\[
 \tfrac12\log3+
 \max\{0,\log3+2\log q+2[q\log q/(q-1)-\log(q-1)]-4.83\}.
\]
Il provient du discriminant et de \(|\{z,z^{-1}\}|=2\). Même en ajoutant la correction sauvage \(3\log3\), le seuil archimédien 10 et \((\log 2)/6\), il est strictement inférieur à 20, par exemple avec \(\log3<1.10,\ \log q<1.18,\ \log(q-1)>.81,\ \log2<.70\). Puisque \(Y\le\sqrt{2P}\), donc \(H/3\le(\log P+\log2)/6\), et \(.23567-1/6>.069\), la moyenne des deux applications donne :
\[
  .069\log P < W_E(P)+20,\qquad
 W_E(P)=\sum_{p\mid P} E(v_p(P))\log p. \tag{S}
\]
Cette application ne réclame ni \(3\mid P\) ni l'énoncé de la conjecture de Beal.

## 3. Majorant uniforme des poids

Un premier \(p\mid P\) est \(\le n\) et \(p\nmid n\). Si \(p\ne2\), chaque \(t\le\lfloor n/p\rfloor\) avec \((t,n)=1\) donne un multiple \(pt\) dans \(R(n)\); on ignore les contributions supplémentaires des multiples de \(p^2\) et des puissances suivantes. Parmi \(1,\ldots,j\), \(1\le j\le14\), il y a au moins \(j-\lfloor j/3\rfloor\) valeurs premières avec \(n\) : pour \(n=\ell^a\) impair, le nombre écarté est \(\lfloor j/\ell\rfloor\le\lfloor j/3\rfloor\); sinon seuls des multiples de 7 peuvent être écartés dans cet intervalle, puisque les premiers admissibles suivants sont \(\ge17\). Le premier 2 de \(P\) a déjà multiplicité \(>10\), suffisante pour toute la ligne. Les premiers absents ont poids réel \(0\), donc ne gênent pas la majoration.

Par conséquent pour les seuils
\[
 (j_2,j_3,\ldots,j_{10})=(2,4,5,7,8,10,11,13,14)
\]
et \(\theta(x)=\sum_{p\le x}\log p\), le poids réel de chaque premier est majoré par le poids décroissant hypothétique \(E(1)-\sum_{k=2}^{10}(E(k-1)-E(k))\,\mathbf 1_{p\le n/j_k}\). Ceci donne
\[
 W_E(P)\le .736\,\theta(n)-\sum_{k=2}^{10}(E(k-1)-E(k))\theta(n/j_k).
\]
Par [Rosser–Schoenfeld, théorèmes 9 et 10, p. 71][RS], \(\theta(x)<1.01624x\) pour \(x>0\) et \(\theta(x)>.98x\) pour \(x\ge7481\). Ici \(n/j_k\ge10^6/14>7481\) pour chaque \(k\), sans hypothèse sur RH. Le coefficient obtenu vaut exactement
\[
 .736(1.01624)- .98\sum_{k=2}^{10}\frac{E(k-1)-E(k)}{j_k}
 = .565913968671\ldots < .566 .
\]
Ainsi \(W_E(P)<.566 n\).

## 4. Minoration uniforme de la taille

Les \(\varphi(n)\) unités positives, ordonnées, ont leur \(i\)-ième valeur \(\ge i\). Il en résulte \(R(n)\ge\varphi(n)!\) puis, par comparaison de la somme des logarithmes à son intégrale,
\[
 \log P\ \ge\ \varphi(n)(\log\varphi(n)-1)-\log4 .
\]

Écrivons \(b=\varphi(n)/n\). Si \(n\) est une puissance première impaire, \(b\ge2/3\). S'il a au plus quatre facteurs premiers admissibles, \(b\) est au moins \( (6/7)(16/17)(22/23)(30/31)>2/3\), en les remplaçant par les premiers admissibles les plus petits.

Pour \(r\ge5\) facteurs admissibles, soient \(q_1<q_2<\cdots\) les premiers \(\pm1\bmod8\), \(U_r=\prod_{i\le r}q_i,\ \gamma_r=\prod_{i\le r}(1-1/q_i),\ Q_r=U_r\gamma_r\). On a \(n\ge U_r,\ b\ge\gamma_r,\ \varphi(n)\ge Q_r\). L'expression \(\gamma_r(\log Q_r-1)\) est croissante. En effet, pour \(q=q_{r+1}\) son accroissement est
\[
 \frac{\gamma_r}{q}\bigl((q-1)\log(q-1)-\log Q_r+1\bigr)>0
\]
car \(\log Q_r\le r\log(q-1)\) et \(q-1\ge r\). Les cinq premiers sont \(7,17,23,31,41\) et \(\gamma_5=2534400/3478727>.72\), \(Q_5=2534400>2^{21}\). Par conséquent \(b(\log\varphi(n)-1)>.72\,(14-1)> (2/3)\,12.4\) dans cette branche.

Pour \(b\ge2/3\) et \(n\ge10^6\), on a également \(\log\varphi(n)\ge\log(2\cdot10^6/3)>13.4\). Dans les deux branches,
\[
 .069\log P > .5704\,n-.1 > .566\,n+20
\]
pour \(n\ge10^6\), contredisant (S). Les bornes logarithmiques élémentaires et la comparaison sont contrôlées dans le script rationnel joint. La preuve ne suppose aucune borne sur \(r\).

## 5. Vérification exhaustive de l'intervalle fini

Première identité exacte, utilisée par le générateur (avec \(\mu\) de Möbius) :
\[
 R(n)=\prod_{d\mid n}\bigl[d^{n/d}(n/d)!\bigr]^{\mu(d)} .
\]
L'exposant effectif d'un facteur \(k\le n\) avant collecte est \(\sum_{d\mid(k,n)}\mu(d)\), donc exactement l'indicatrice \((k,n)=1\). De même, si \(p\nmid n\), compter les multiples \(p^j t\) dans ce produit donne
\(v_p(R(n))=\sum_{j\ge1}\#\{t\le n/p^j:(t,n)=1\}\).
Si \(p\mid n\) sa valuation est nulle.

Deuxième identité, utilisée par le vérificateur indépendant, sans Möbius :
\[
 n!=\prod_{d\mid n}d^{\varphi(n/d)}R(n/d).
\]
Elle résulte de la partition selon \(d=\gcd(k,n)\) : les termes du groupe sont \(d\,t\), \((t,n/d)=1\). Cette identité donne \(R(n)\) par récurrence, en isolant le terme \(d=1\).

Pour chaque \(n\in[1,10^6-1]\) sauf \(4,5\), le certificat fournit \(q>10^6\) premier, \(q\equiv3\bmod4\), et \(0<a<q\), tels que \(R(n)+1+a^2\equiv0\bmod q\). Les factorielles, les bases \(d\), et tous les produits à inverser sont non nuls modulo \(q\), car composés de facteurs positifs strictement inférieurs à \(q\). Le générateur utilise la première formule; le vérificateur utilise la seconde et compare d'abord cette dernière à la définition avec \(\gcd\) jusqu'à 1000 pour chaque premier effectivement utilisé. Le premier \(q\) est choisi dans une table déterministe de 32 premiers; les premières 23 entrées suffisent. Le vérificateur contrôle la primalité avec un crible distinct, les bornes, la couverture exacte, la congruence et l'absence de données surnuméraires. Une racine \(y\) donnerait \((y/a)^2=-1\bmod q\), impossible par Fermat (l'exposant \((q-1)/2\) est impair). Un résidu nul ne donne jamais un certificat car \(a\ne0\bmod q\).

Le calcul vérifié couvre **999 997** exclusions, remettant exactement \(R(4)=3,\ R(5)=24\) au calcul direct. Voir les commandes, les journaux et SHA256SUMS dans le dossier. Aucune hypothèse probabiliste n'intervient dans le rejet.

[KL]: https://www.numdam.org/item/10.5802/jtnb.631.pdf#page=11
[Hotta]: https://hexagonmath.org/2612.02559v1
[OAI]: https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676
[Tariolle]: https://arxiv.org/html/2612.26449v1
[RS]: https://doi.org/10.1215/ijm/1255631807

