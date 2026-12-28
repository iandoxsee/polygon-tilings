---
title: "New prime divisors of odd multiplicity in the Fibonacci sequence"
author: "Ian Doxsee"
subtitle: "Research draft for independent review • Extensive assistance from Astra 6.3"
geometry: margin=0.91in
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# The proposed classification

A prime is **new at $N$** if it divides $F_N$ and none of $F_1,\ldots,F_{N-1}$. It has odd multiplicity if its exponent in $F_N$ is odd. This lets a new prime detect a failure of squareness. For example, $F_9=34$ has the new prime $17$, while the only prime of $F_6=8$ already divides $F_3=2$.

**Theorem A (proposed).** For ordinary Fibonacci numbers $F_0=0,F_1=1,F_{j+2}=F_{j+1}+F_j$, a new prime of odd multiplicity exists at every $N>2$ except $6$ and $12$. If the prime must also avoid the discriminant 5, add the exception $N=5$. The sharp threshold for every subsequent term is 13 since $F_{12}=144$.

This is the Fibonacci case of the odd-multiplicity question in [A. Granville, Acta Arith. 155 (2012), §7](https://doi.org/10.4064/aa155-4-7). It allows multiplicities $3,5,\ldots$. The argument is offered for scrutiny and makes no priority claim.

**Theorem B (proposed).** For any positive odd coefficient $B$ use $F_{j+2}(B)=B F_{j+1}(B)+F_j(B)$ with the same initial values. Put
$$
 C_N(B)=\prod_{d\mid N} F_{N/d}(B)^{\mu(d)} .
$$
The only squares are $C_1=1$, $C_2=B$ when $B$ is square, and $C_6(1)=4$. This result about the cyclotomic factor alone would leave an important ambiguity in Theorem A. An old prime times a square is nonsquare but could have no new prime of odd multiplicity.

## Proof map

For $N>1$, $C_N$ is the homogeneous cyclotomic polynomial $\Phi_N(\alpha,\beta)$ at the two roots of $X^2-BX-1$. Indeed the factors $\alpha-\beta$ cancel by Möbius inversion. Its value is a positive integer by symmetry, algebraic integrality and the defining product. Use $C_1=1$. Then $F_N=\prod_{m\mid N}C_m$. A prime first appearing in $F_N$ has the same valuation in $C_N$.

Write $N=2^a3^b M$, $(M,6)=1$. Within each part equation numbers and auxiliary symbols are local. In particular $H$ has different definitions on opposite sides of the boundary $b=2$.

* **Part I** gives the tripling obstruction used for $b\le1$. **Parts II, III and IV** prove Theorem B for $b\le1$ at $a=0,1,\ge2$ respectively and for $M=1$ with arbitrary $b$. **Part V** rules out inherited primes for Theorem A in those same ranges. It also verifies the small exceptions.
* **Parts VI and VII** handle $b\ge2$, $M>1$, for all $a$ at once. Part VI evaluates local characters. Part VII proves their simultaneous vanishing would imply impossible bounded denominators. It eliminates both squares and inherited-prime times square for $B=1$. Its square branch works for general odd $B$ because $V_w(B)$ is odd for $w=M/\operatorname{rad}(M)$, the local formulas hold for that coefficient, and the projective obstruction is independent of $B$.
* **PS §§3–5** in the background supplement supply the permutation congruence, projective formulas, cone sum and modular-unit argument. Neither the Pell theorem nor the finite Pell sign certificate is used. Part VII proves the details that change at nonsquarefree levels.

This exhausts $N$, with $F_1=F_2=1$, $F_5=5$, $F_6=8$ and $F_{12}=144$ giving the conventions and exceptions. All checks in the accompanying files are optional diagnostics.

## Consequences for products

**Corollary.** Subject to Theorem A, a finite set of positive indices has square Fibonacci product precisely when it is a union of some of the four disjoint sets
$$
 \{1\},\quad \{2\},\quad \{3,6\},\quad \{12\}.
$$
Consequently for any $N\ge12$ there are exactly 16 square subsets among the first $N$ indices, counting the empty subset. The square-class rank is $N-4$.

Indeed all four products equal squares. Toggle these relations to remove $1,2,6,12$. Toggling preserves squareness since repeated entries contribute squares. In any remaining nonempty set the largest index has a prime with odd exponent absent from all smaller indices. This is impossible for a square.

**Higher powers.** Let $c_j$ be integers of finite support and $d_m=\sum_{m\mid j}c_j$. For $s\ge1$, the product $\prod_j F_j^{c_j}$ is a $2^s$-th power in $\mathbb Q$ exactly when each of
$$
 d_3+2d_6+d_{12},\qquad d_4+d_{12},\qquad
 d_m\quad(m\ge5,\ m\notin\{6,12\})
$$
is divisible by $2^s$. Rewrite the product as $\prod C_m^{d_m}$ and use $C_3=2,C_4=3,C_6=4,C_{12}=6$. This gives the displayed exponents after eliminating $C_6,C_{12}$. At the largest index with exponent not divisible by $2^s$, take the valuation at its new prime of odd multiplicity. All larger contributions vanish modulo $2^s$ and all smaller contributions vanish exactly. This contradicts the power condition. Sufficiency is immediate. For $N\ge12$ the map from $c$ to $d$ is unit triangular, so there are $2^{4s}$ solutions modulo $2^s$.

## A mixed multiple of nine

Take $N=153=9\cdot17$. The prime $17$ is old because $F_9=34$. Yet the cyclotomic factor still contains it. Directly,
$$
 C_{153}=\frac{F_{153}F_3}{F_{51}F_9}
        =17\cdot 7\,175\,323\,114\,950\,564\,593.
$$
The second factor is $16\bmod17$, so all copies of the old prime have been removed. It is $6\bmod13$, whereas the squares modulo 13 are $0,1,3,4,9,10,12$. Thus a new prime must contribute an odd exponent. We never had to factor the large integer. Here the useful modulus is itself $F_7$. Parts VI and VII replace this lucky choice by a family of tests that cannot all fail.

## Context and review status

Granville discusses earlier Jacobi formulas of [Rotkiewicz](https://doi.org/10.1007/978-94-009-4311-7_19). The rank reduction is standard, compare [Alecci, Miska, Murru and Romeo, Theorem 14](https://arxiv.org/abs/2308.10216). Relevant working-paper abstracts by Kevin Fathi discuss [prime pairs](https://doi.org/10.5281/zenodo.22862687), [first appearances](https://doi.org/10.5281/zenodo.23620415) and [indices $11q$](https://doi.org/10.5281/zenodo.23619132). The earlier texts and other recent work warrant further comparison.

Ian Doxsee used Astra 6.3 extensively for exploration, derivation, checking and exposition. ChatGPT and Codex also assisted with mathematical analysis, adversarial checks and writing. Independent passes by AI tools found an incorrect congruence in a precursor of Part IV. The corrected argument appears here and the audit record gives the counterexample. These passes do not constitute external peer review.

\clearpage

# Part I. A tripling obstruction for the doubling differences

Use PS §§4–5 for the cotangent and sawtooth definitions, path calculation and modular-unit facts.

**Proposition.** Let $n$ be squarefree and coprime to 6 with at least two prime factors. There exists $t\bmod n$ with $j_T[3t:1]\ne j_T[t:1]$.

Suppose to the contrary that equality holds throughout the affine chart. By affine reduction (Section 4) it holds on all projective positions. Indeed replacing $c$ by $3c$ preserves each coordinate gcd and multiplies the reduced affine argument by 3, since 3 is a unit. Simultaneous unit scaling gives the same invariance for the second entry. Write $j(c,d)=j_T[c:d]$.

## An edge weight

Represent a rational vertex by a primitive column $u=(a,c)$ up to sign, allowing infinity. Two vertices are joined when their determinant has absolute value one. For an unoriented edge $u=(a,c),v=(b,d)$ put
$$
E(u,v)=[a\text{ odd}]j(d,c)+[b\text{ odd}]j(c,d)\in\mathbb F_2.
$$
This is well defined by separate negation invariance of $j$, and $\gcd(c,d,n)=1$ by the determinant condition. The four-term identity of Section 4 is
$$
j(c,d)+j(d,c)+j(c-d,d)+j(c-d,c)=0.
$$
This includes cases $c,d,c-d$ zero modulo $n$, by $j(1,1)=0$ and vanishing at zero coordinates.

For $w=u+v$, we claim $E(u,v)=E(u,w)+E(w,v)$. For $a,b$ odd, the right side is $j(c+d,c)+j(c+d,d)$, giving equality by the four-term identity at $(c,-d)$. For $a$ even and $b$ odd it is $j(c,c+d)+j(d,c+d)+j(c+d,d)$, giving equality by the identity at $(c+d,d)$. The remaining case follows on exchanging endpoints. The claim also holds with $w=u-v$ by replacing $v$ by $-v$.

The sum of $E$ along a finite path depends only on the endpoints. Here is an elementary proof. Compare any two paths by forming a closed walk, normalize denominators nonnegative, and choose a vertex $a/c$ of maximal denominator $c>1$. Its neighbors have denominators strictly below $c$. There are exactly two possible neighbors with such denominators, one for each sign of the determinant, since their denominators solve $ad\equiv\pm1\pmod c$ with $0<d<c$. These columns sum to $(a,c)$ and are adjacent. A backtrack at the vertex contributes zero. Otherwise replace the two incident edges by the single edge between its neighbors, preserving the sum. Iteration leaves only integer vertices and infinity. Adjacent integers are consecutive, hence each edge between integers can be replaced by two via infinity. The resulting closed walk has zero total.

## Comparing two paths

For $M=(\begin{smallmatrix}a&b\\ C&d\end{smallmatrix})$ with $C>0$, write $M^{[h]}=(\begin{smallmatrix}a&b/h\\ hC&d\end{smallmatrix})$ when integral. Use $R$ from Section 5 of PS. Let $A(M)$ denote the sum of $E$ on a path from infinity to $a/C$. We claim, without any vanishing assumption, that for $M\in\Gamma(2n)$
$$
R(M)-R(M^{[2]})\equiv 8 A(M)\pmod {16}.
$$

Indeed take a decreasing unimodular path as in Section 5. Subdivide each edge with two odd numerators once by the vector sum. Numerators now alternate parity and the number of edges is even. Halve every fraction in lowest terms, preserving edge determinants and count. Write $Y,Y'$ for the two path sums of $D$. On each edge one denominator doubles, namely the one at the odd numerator. Thus $(Y-Y')/2$ modulo two sums the defining expression for $E$ with $j_D$ in place of $j_T$. The difference sums to zero by the correction formula of Section 4. For each $p\mid n$ one has $[p\nmid cd]=1+[p\mid c]+[p\mid d]$ modulo two, and both endpoints are divisible by $p$ in the denominator. Hence $Y-Y'\equiv2A(M)\pmod4$. By the path congruence of Section 5, $-12(Y-Y')\equiv n(R(M)-R(M^{[2]}))\pmod{16}$, giving the claim since $n$ is odd.

Now take $M\in\Gamma(6n)$ with $C>0$. Subdivide each edge for which both numerators are prime to 3 once, by $u+v$ or $u-v$, choosing the sign so the inserted numerator is divisible by 3. The new path need not be decreasing, but its $E$ sum is unchanged. Exactly one numerator of each edge is divisible by 3. Divide all fractions by 3 in lowest terms. This changes the edge determinant only by sign if we change representatives, preserves numerator parity and triples just one denominator on each edge. By the assumed tripling invariance the $E$ sum is again unchanged. The resulting path ends at $a/(3C)$ and starts at infinity. Path independence and $M^{[3]}\in\Gamma(2n)$ give
$$
A(M)=A(M^{[3]}),\qquad
R(M)-R(M^{[2]})-R(M^{[3]})+R(M^{[6]})\equiv0\pmod {16}.
$$

## Modular contradiction

Put $f=\varphi(n)$ and
$$
V(z)=\left(\frac{\eta(z/2)}{\eta(z)}\right)^f\prod_{r\mid n}\left(\frac{\eta(rz)}{\eta(rz/2)}\right)^{\mu(n/r)},\qquad
Z(z)=\frac{V(z)}{V(z/3)}.
$$
Use the logarithms defined additively from the canonical logarithm of eta. For $M\in\Gamma(6n)$, $C>0$, the logarithmic transformation formula in Section 5 applied to $M$ at $z$ and $M^{[3]}$ at $z/3$ yields
$$
\log Z(Mz)-\log Z(z)=\frac{\pi i}{12}
\big(R(M)-R(M^{[2]})-R(M^{[3]})+R(M^{[6]})\big).
$$
Consequently $W=\exp(3\log Z/2)$ is invariant under $M$. Inversion gives negative $C$ and cancellation of leading eta exponents gives the translations at $C=0$. As in Section 5, $W^{16}=Z^{24}$ is a weight-zero product of rational dilations of the modular discriminant, so $W$ is meromorphic at all cusps. Its expansion in $\exp(2\pi i z/(6n))$ is rational and therefore must have bounded denominators, by the congruence cusp form argument of Section 5.

But for $X=\exp(\pi i z/3)$, $V(z/3)=1+(\mu(n)-f)X+O(X^2)$ and $V(z)=1+O(X^3)$ are integral power series. Thus $Z^3$ has odd linear coefficient, and $W=(Z^3)^{1/2}$ has coefficient of $X^j$ of valuation $-j-v_2(j!)$ by the binomial argument of Section 5. Since $X$ is the $n$th power of the local parameter, this is the desired contradiction.


# Part II. Primitive factors of Fibonacci-type recurrences at odd indices not divisible by nine

Let $F_0=0,F_1=1,F_{j+2}=B F_{j+1}+F_j$ for any odd positive integer $B$ and $C_N=\prod_{d\mid N}F_{N/d}^{\mu(d)}$, so that $F_N=\prod_{d\mid N} C_d$. A product of all the terms $F_{N/d}$ over squarefree $d\mid N$ has the same rational square class as $C_N$.

**Theorem.** For every positive odd $B$ and every odd $N>1$ with $9\nmid N$, $C_N$ is not a square. This includes the Fibonacci sequence at $B=1$. The argument also treats every power of three. We first handle the indices coprime to six, then treat a single factor of three in Section 5.

For the companion numbers put $V_j=F_{j-1}+F_{j+1}$ for $j\ge1$ and $V_0=2$. For the recurrence matrix $M=\left(\begin{smallmatrix}B&1\\1&0\end{smallmatrix}\right)$,
$$
M^j=\begin{pmatrix}F_{j+1}&F_j\\F_j&F_{j-1}\end{pmatrix},\qquad \operatorname{tr}(M^j)=V_j.
$$
Modulo two, $F_j$ and $V_j$ vanish exactly when $3\mid j$. For odd $u$ with $3\nmid u$, $U_j=F_{uj}/F_u$ has odd coefficient $A=V_u$ in $U_{j+2}=A U_{j+1}+U_j$ by Cayley–Hamilton applied to $M^u$ with determinant $-1$.

### Prime powers

When $N=p^b$ for a prime $p>3$, put $u=p^{b-1}$. Then $C_N=U_p$. Let $D$ be the recurrence matrix with entry $A$ in place of $B$, and let $T_j$ be its trace at exponent $j$. Write $p=2^s h\pm1$ with $s\ge2$ and $h$ odd. We have $T_2=A^2+2\equiv3\bmod4$ and $T_{2j}=T_j^2-2$ for even $j$. Thus $T_{2^{s-1}}\equiv3\bmod4$. Modulo this positive integer, Cayley–Hamilton gives $D^{2^s}=-I$. The off-diagonal entries of both $D$ and $D^{-1}$ are 1, so $U_p\equiv-1$, impossible for a square since the modulus has a prime divisor congruent to 3 modulo four. This standard companion-number argument applies to every odd multiplier greater than 1.


## 1. An elementary Jacobi formula

Let $U_0=0,U_1=1,U_{j+2}=A U_{j+1}+U_j$ for any odd positive integer $A$. Write $o(x)$ for the odd part of $x$. For coprime positive odd $a,m$ put
$$
 f_m(a)=\sum_{m/6<i\le m/3}
 \left(\left\lfloor ai/m\right\rfloor+\left\lfloor 2ai/m\right\rfloor\right)\pmod2 .
$$
Then
$$
 \left(\frac{U_a}{o(U_m)}\right)=(-1)^{f_m(a)}. \tag{1}
$$

Indeed $U_j$ at odd $j$ is a polynomial in $A^2$ and hence agrees with the ordinary Fibonacci number of index $j$ modulo eight. For odd indices $j=1,3,5,7,9,11$ modulo 12, the residues are $1,2,5,5,2,1$. This follows by the recurrence (the residues of the odd terms repeat over a shift of 12). Thus $o(U_j)\equiv1\bmod4$. The addition formulas give strong divisibility by Euclidean reduction and the matrix of the recurrence has $m$th power $U_{m+1} I$ modulo $U_m$. Its determinant shows $U_{m+1}^2\equiv-1\bmod U_m$. Thus the symbol in (1) does not change under $a\mapsto a+2m$ or $a\mapsto-a$ since $U_{-a}=U_a$. The floor bit has the same invariances by termwise inspection.

Interchanging $a,m$ alters the symbol bit by
$$
 [3\mid m] [a\equiv\pm5\bmod12]+[3\mid a][m\equiv\pm5\bmod12]
$$
by quadratic reciprocity on the odd parts, with the indicated powers of two restored. To do the same for floors, replace the $2i$ in the second sum by $j$. In $(m/3,2m/3)$ the pair $j,m-j$ contributes the same floor parity at either member, and exactly one is even. The upper endpoint gives an extra $[3\mid m]\lfloor a/3\rfloor$ modulo two since $\lfloor2a/3\rfloor\equiv\lfloor a/3\rfloor$ for odd $a$ coprime to 3. Consequently
$$
 f_m(a)=\sum_{m/6<i<m/2}\lfloor ai/m\rfloor+[3\mid m]\lfloor a/3\rfloor\pmod2.
$$
Adding the transposed version, the two reciprocal floor rectangles give
$$
 \lfloor m/2\rfloor\lfloor a/2\rfloor+\lfloor m/6\rfloor\lfloor a/6\rfloor
 +[3\mid m]\lfloor a/3\rfloor+[3\mid a]\lfloor m/3\rfloor \pmod2.
$$
The line through the origin has no positive lattice point in either rectangle, as $a,m$ are coprime. For odd $a$ prime to three the floors at $a/2,a/6$ have equal parity. For $3\mid m$ their counterparts at $m/2,m/6$ have opposite parity. This recovers exactly the same correction. Signed division by multiples of twice the smaller index and interchange now prove (1), ending at an index 1.

## 2. From the Jacobi bit to Dedekind sums

Let $(m,6)=1$ and $(m,a)=1$, $a$ odd. Define $J_m(x)$ as the set of $1\le i\le(m-1)/2$ for which $xi\bmod m>m/2$, and $N_m(x)=|J_m(x)|$. Use $e(m)=[m\equiv\pm3\bmod8]$. The interval in the first definition of $f_m$ is $J_m(3)$. The parity of $\lfloor 2ai/m\rfloor$ is membership in $J_m(a)$, and that of $\lfloor ai/m\rfloor$ is membership in $J_m(a/2)$ plus $i$ modulo two (use $(a+m)/2$). The sum of $i$ over the interval is $e(m)$ modulo two by checking $m\bmod24$.

By permutation of the pairs of opposite residues, $2|J_m(x)\cap J_m(y)|=N_m(x)+N_m(y)-N_m(y/x)$, and $N_m$ is additive modulo two on products of units. Suppress the subscript $m$. This gives
$$
 2f_m(a)-2e(m)\equiv N(a)-N(a/2)-N(a/3)+N(a/6)\pmod4 .
$$
Indeed the term discarded is $2(N(3)+N(a/2)-N(a/6))$. Section 3 of PS gives $N(x)\equiv m^2(s(1,m)-s(x,m))\pmod4$ by the permutation sum of squared differences. Therefore
$$
 2f_m(a)-2e(m)\equiv s(a,m)-s(a/2,m)-s(a/3,m)+s(a/6,m)\pmod4 . \tag{2}
$$
The sign on the right is immaterial because the combination is even and $m^2\equiv1\bmod4$. Congruences of rationals here use the valuation at two. All arguments after division are modular.

## 3. Handling every nonunit position

Write $n=\operatorname{rad}(N)$, $w=N/n$. Assume $n$ has at least two prime factors and $(N,6)=1$. Use $D,j_D,j=j_T$ as in Section 4 of PS. At $t\bmod n$ define
$$
 H(t)=j(t)+j(t/3)=j_D(t)+j_D(t/3),
$$
where $j(t)=j[t:1]$. The comparison in that section applies since tripling preserves the pattern of prime divisibility.

Let $g=(t,n)$ and choose an odd positive integer $a$ with $t\equiv ga\bmod n$, $(a,n/g)=1$, $(a,F_{wg})=1$. This is possible by the Chinese remainder theorem, since the prescribed residue is a unit modulo $n/g$. For $d\mid n$ write $h=(d,g)$, $m=d/h$, $v=g/h$. Then $(va,m)=1$. By the affine divisor formula for $D$,
$$
 D(t,1)=n\sum_{d\mid n}\mu(n/d)s(va,m).
$$
Indeed inclusion-exclusion first gives $s(t,d)$, and cancelling the common divisor $h$ gives $s(va,m)$. Apply (2) at all the terms and divide by two. The weights $n\mu(n/d)$ are odd, so
$$
 H(t)=\sum_{d\mid n}(f_m(va)+e(m))\pmod2.
$$
For $t=1$ this gives $H(1)=0$ since $f_m(1)=0$ and the additive bit $e$ sums to zero over the divisors of a squarefree number with at least two prime factors.

Assume now that $C_N$ is a square. Put $R=F_{wga}/F_{wg}$. We show
$$
 H(t)=H(g). \tag{3}
$$
Modulo $F_{wg}$ one has $R\equiv a F_{wg+1}^{a-1}$ by expanding the $a$th power of the $wg$th power of the recurrence matrix, written $F_{wg+1}I+F_{wg}\left(\begin{smallmatrix}0&1\\1&-B\end{smallmatrix}\right)$ and dividing an off-diagonal entry by $F_{wg}$. Thus $R$ is coprime to $F_{wg}$. Also $(F_{wga},F_{wd})=F_{wh}$ by strong divisibility. Therefore $R$ is coprime to every $F_{wd}$.

Split the denominator $F_{wd}=F_{wh}U_m$, where $U_j=F_{whj}/F_{wh}$ satisfies the recurrence of Section 1 with $A$ the Lucas number $F_{wh-1}+F_{wh+1}$, odd because $3\nmid wh$. The equality of recurrences follows from the trace and determinant of the $wh$th matrix power. Here $R=U_{va}/U_v$. In the product of symbols $(R/F_{wd})$ over all $d\mid n$, the $F_{wh}$ parts cancel since each $h$ occurs $2^{\omega(n/g)}$ times when $g<n$. The remaining symbols have bits $f_m(va)+f_m(v)$ by (1). Their total is zero because $\prod_{d\mid n}F_{wd}$ is an odd square by assumption. This proves (3). For $g=n$ both arguments represent zero.

## 4. Four equations force tripling invariance

For a projective position put $H(c,d)=j[3c:d]+j[c:d]$. By (3), the affine reduction of Section 4 of PS and invariance of the gcd under multiplying by 3, this bit depends only on $(cd,n)$. In particular dividing either coordinate by 3, multiplying either by 3 or exchanging coordinates gives the same correction. Write $K(x,y)=j[x:y]+j[y:x]$. Then $K$ is unchanged by multiplying either coordinate by 3. The four-term equation says
$$
 K(x,y)=j[x-y:y]+j[x-y:x].
$$
For $t\not\equiv0,1,3\bmod n$, use the local notation $B=t-1,C=t-3$. Apply this identity at
$$
 (1,t),\quad (3,t),\quad (C,B),\quad(C,3B).
$$
Each pair is primitive, with nonzero coordinates and difference. For the last two, the differences are $-2,-2t$ respectively. Using evenness and $j[2x:y]=j[y:x]$ gives
$$
\begin{aligned}
 K(1,t)&=j[B:t]+j(B),\\
 K(3,t)&=j[C:t]+j(C)+H(C,1),\\
 K(C,B)&=j(B)+j(C),\\
 K(C,3B)&=j[B:t]+H(B,t)+j[C:t].
\end{aligned}
$$
Adding yields $H(C,1)=H(B,t)$. For every proper divisor $g$ of $n$, choose $t\equiv3\bmod g$ and $t\equiv2\bmod n/g$. Then $(C,n)=g$, $(Bt,n)=1$, so $H(g)=H(1)=0$. Also $H(0)=0$. This proves $j[3c:d]=j[c:d]$ on all positions.

The tripling obstruction for the projective doubling bit, proved in Part I, contradicts this identity. Thus $C_N$ is nonsquare.

## 5. Extension to exactly one factor of three

In fact for $N=3M$, $(M,6)=1$, $M>1$, the same nonsquareness result holds. The cyclotomic product now gives
$$
 C_{3M}=\prod_{d\mid n}(F_{3wd}/F_{wd})^{\mu(n/d)},\qquad n=\operatorname{rad}(M),\quad w=M/n.
$$
The quotient equals $V_{wd}^2+1$ for odd $wd$, by the geometric sum and $\det(M_B^{wd})=-1$ for the original recurrence matrix $M_B$. Thus every numerator $F_{3wd}$ has valuation one at two and the product has valuation zero. Use odd parts of all denominators for Jacobi symbols.

As in Section 3 choose $g\mid n$ proper and pick a positive odd $a$ prime to $(n/g)F_{3wg}$, prescribing $3a$ arbitrarily among units modulo $n/g$. Put
$$
 R=F_{3wga}/F_{3wg}.
$$
As before $R$ is prime to all $F_{3wd}$, hence to $F_{wd}$ also. For $h=(d,g)$, $m=d/h$, $v=g/h$, the symbols from $o(F_{3wh})$ and $F_{wh}$ again cancel over $d$. On the quotient $F_{3wd}/F_{3wh}$ the coefficient of the local recurrence is $V_{3wh}$, which is even. For a positive even coefficient, $U_j\equiv1\bmod4$ at odd $j$ because $U_j$ is a polynomial in the square of that coefficient with constant 1. Therefore $(U_b/U_m)=1$ for coprime odd positive $b,m$, by the same Euclidean argument as (1) with trivial reciprocity correction. Taking $b=va,v$ gives a trivial sign on this quotient.

On $F_{wd}/F_{wh}$, however, the local coefficient is odd. Formula (1) applied to $R=U_{3va}/U_{3v}$ gives the bit $f_m(3va)+f_m(3v)$. Both arguments are coprime to $m$. Thus a square entails
$$
 \sum_{d\mid n}(f_m(3va)+f_m(3v))=0\pmod2.
$$
When $n$ has at least two prime factors, this says $H(3ga)=H(3g)$ at every proper $g$. This proves (3), since $3a$ runs over all units modulo $n/g$. Section 4 applies unchanged.

For $n=p$ prime, take $g=1$. One obtains $f_p(3a)=f_p(3)$ for every allowed $a$. Since the odd lift of a residue is unique modulo $2p$, this says that $f_p$ is constant on odd arguments prime to $p$, hence zero by $f_p(1)=0$. Write $p=2^s h'\pm1$ as in the prime-power calculation above. For $k=2^{s-1}$,
$$
 \left(\frac{V_k}{F_p}\right)
 =\left(\frac{F_p}{V_k}\right)=\left(\frac{-1}{V_k}\right)=-1,
$$
using $F_p\equiv1\bmod4$, $V_k\equiv3\bmod4$ and $F_p\equiv-1\bmod V_k$. But $F_{2k+p}\equiv F_{p+1}F_{2k}$ and $F_{k+p}\equiv F_{p+1}F_k$ modulo $F_p$. Thus $V_k=F_{2k}/F_k$ has character $(-1)^{f_p(2k+p)+f_p(k+p)}=1$, a contradiction.

For $M=1$, more generally $C_{3^a}=V_{3^{a-1}}^2+1$ for every $a\ge1$, strictly between squares. This completes the exclusion for all odd $N>1$ with $9\nmid N$.


# Part III. Companion symbols and twice an odd index

Let $F_j=F_j(B)$, $V_j=V_j(B)$, $C_N=C_N(B)$ be as in Part II, with $B$ positive and odd unless specified. Write $o(x)$ for the odd part of a positive integer and $(a/b)$ for the Jacobi symbol with odd positive denominator.

**Conclusion.** For $M>1$ coprime to six, neither $C_{2M}$ nor $C_{6M}$ is a rational square. Also $C_2=B$, and among $C_{2\cdot 3^a}$ with $a\ge1$ the sole square occurs at $a=1,B=1$, where $C_6=4$.

## 1. A descent with odd and even indices

For odd $m>0$ and arbitrary $t$ coprime to $m$, define
$$
Q(m,t)=\left(\frac{V_{2t}}{o(V_m)}\right)
        \left(\frac{F_{4t}}{o(F_m)}\right),\qquad
\chi=-\left(\frac2B\right).
$$
We claim
$$
Q(m,t)\left(\frac{-1}{o(V_m)}\right)
\left(\frac{-1}m\right)\chi^{[3\mid m]}=\left(\frac{-2}B\right). \tag{1}
$$
The symbols are nonzero. For the $F$ terms use strong divisibility, and for $V$ use $M_B^{2m}=I$ modulo $V_m$ and $M_B^{4t}=-I$ modulo $V_{2t}$, with $M_B$ the recurrence matrix. Raising each relation to match exponents excludes common odd divisors (the case $t=0$ is immediate). The two symbols are unchanged on $t\mapsto t+m$ since $M_B^{4m}=I$ modulo $F_m$ as well. They are also unchanged on $t\mapsto-t$ since $V_{-2t}=V_{2t}$ and $o(F_m)\equiv1\pmod4$ by Part II §1.

For $m>1$, reduce to $0<t<m/2$. Set $m'=|m-4t|$ and $\epsilon=\operatorname{sgn}(m-4t)$. Then $0<m'<m$, $\gcd(m',t)=1$. We verify invariance of the left of (1) on replacing $m$ by $m'$. Put $L=V_{2t}$, $P=F_{2t}$, so $F_{4t}=LP$. From $M_B^{4t}=-I$ modulo $L$ and $M_B^{4t}=I$ modulo $P$, and from $V_{-j}=-V_j$, $F_{-j}=F_j$ for odd $j$, we have
$$
V_{m'}\equiv-\epsilon V_m\pmod L,\qquad
F_{m'}\equiv-F_m\pmod L,\qquad
F_{m'}\equiv F_m\pmod P. \tag{2}
$$
The odd parts of $L,P$ are coprime since $V_j=2F_{j+1}-BF_j$.

If $3\nmid t$, then $L,P$ are odd and $L\equiv3\pmod4$ from $V_{2t}=V_t^2-2(-1)^t$. For odd $j$, $v_2(V_j)=2[3\mid j]$ by $V_{3k}=V_k(V_k^2+3)$ at odd $k$, starting with $k$ prime to three and iterating. Hence by quadratic reciprocity
$$
\left(\frac L{o(V_j)}\right)\left(\frac{-1}{o(V_j)}\right)
=\left(\frac{V_j}L\right).
$$
The ratio at $m',m$ is $-\epsilon$ by (2). Also $v_2(F_j)=[3\mid j]$ for odd $j$, so
$$
\left(\frac{LP}{o(F_j)}\right)
=\left(\frac{F_j}{LP}\right)\chi^{[3\mid j]} .
$$
Indeed $(2/F_{4t})=\chi$ since $F_4=B(B^2+2)\equiv3B\pmod8$ and $F_{4t}/F_4$ has recurrence with trace $V_4\equiv-1\pmod8$ and determinant $+1$, hence residues $0,1,-1$ periodically. By (2) the ratio of $(F_j/(LP))$ at $m',m$ is $-1$. Finally the ratio of $(-1/j)$ is $\epsilon$. The three ratios multiply to one, after cancellation of $\chi$.

If $3\mid t$, neither $m$ nor $m'$ is divisible by three. Here $L\equiv2\pmod8$, so $o(L)\equiv1\pmod4$. Also
$$
V_{m'}\equiv\epsilon V_m\pmod8,\qquad F_{m'}\equiv F_m\pmod8.
$$
Indeed $M_B^{12}\equiv I\pmod8$ since $M_B^3\equiv I\pmod2$ and two squarings suffice. Thus powers of two in $L,LP$ contribute unchanged symbols. Reciprocity converts the remaining two symbols to $(V_j/o(L))$ and $(F_j/o(LP))$ with no sign correction. Both are unchanged by (2) since $(-1/o(L))=1$. The two $-1$ factors in (1) each change by $\epsilon$, as needed.

The descent ends at $m=1$, where $t$ can be reduced to zero, giving (1).

## 2. Evaluation of the conjectured sign

For $m$ coprime to six, the residues at $m\equiv1,5,7,11\pmod{12}$ are
$$
V_m\equiv B,3B,-3B,-B\pmod8,\qquad F_m\equiv1,5,5,1\pmod8.
$$
Use $M_B^{12}\equiv I\pmod8$ and the odd-index reflection formulas. Hence $(-2/V_m)=(-2/B)(-1/m)$ and $(2/F_m)=(3/m)$. Formula (1) becomes $Q(m,t)=(2/V_m)$. Since $M_B^m=F_{m+1}I$ modulo $F_m$ and $F_{m+1}^2\equiv-1$ there, we have $(F_{m+1}/F_m)=(2/F_m)$ by Euler's criterion at each odd prime divisor. For $t\ge0$ coprime to $m$, Part II §1 now gives
$$
(-1)^{f_m(4t+m)}
=\left(\frac{F_{4t+m}}{F_m}\right)
=\left(\frac3m\right)\left(\frac{F_{4t}}{F_m}\right).
$$
For general $t$ take $g=\gcd(t,m)$ and $u=m/g$. The identities $V_{gj}(B)=V_j(V_g(B))$ at odd $g$ and $3\nmid g$ allow the substitution $B\mapsto V_g(B)$, and the sign is even in $t$. This proves
$$
\boxed{\left(\frac{2V_{2t}}{V_m}\right)
=\left(\frac3u\right)(-1)^{f_u(4t/g+u)}}. \tag{3}
$$
For $t=0$ use $u=1$, $f_1=0$.

A second identity handles the paired factors at indices divisible by three. For **any** positive $A$ divisible by four, odd $m>0$, and any integer $t$,
$$
\left(\frac{2V_{2t}(A)}{o(V_m(A))}\right)=1. \tag{4}
$$
In fact $v_2(V_m(A))=v_2(A)$ by the odd-index trace polynomial, whose linear coefficient is $m$ by the recurrence. Also $V_{2t}(A)\equiv2\pmod{16}$ by evaluating the even polynomial at zero. Thus the symbol in (4) equals $(o(V_m(A))/o(V_{2t}(A)))$ by reciprocity. The latter is unchanged on $m\mapsto|m-4t|$ by (2), since $o(V_{2t}(A))\equiv1\pmod4$ and the valuation of $V_m(A)$ is constant. The original symbol is invariant on $t\mapsto\pm t\pmod m$, so the same descent works, now terminating at $t=0$ even if $\gcd(t,m)>1$.

## 3. Nonsquareness

Write $n=\operatorname{rad}(M)$, $w=M/n$. As rational square classes,
$$
 C_{2M}\sim\prod_{d\mid n}V_{wd},\qquad
 C_{6M}\sim\prod_{d\mid n}V_{wd}V_{3wd}
$$
by $F_{2k}/F_k=V_k$. If the first product is square, take the symbol of $2V_{2wt}$ over the product for arbitrary $t$. If the second is square, take the symbol of $2V_{6wt}$ over its odd part. In the latter case all $o(V_{3wd})$ give sign $+1$ by (4) applied with $A=V_{3w}(B)$. In either case, because multiplication by three permutes residues modulo $n$, we obtain
$$
\prod_{d\mid n}\left(\frac{2V_{2t}(A)}{V_d(A)}\right)=1
\quad\text{for all }t,\qquad A=V_w(B).
$$
Here the symbols depend only on $t\bmod d$ by the matrix argument, and are nonzero.

If $n=p$ is prime, (3) and $d=1,p$ force $f_p(4t+p)$ constant for $p\nmid t$. The odd arguments run over all odd units modulo $2p$, so this contradicts the nonconstancy proved in Part II §5 using $V_{2^{s-1}}$.

If $n$ has at least two prime factors, put $h_d=(t,d)$ and $u_d=d/h_d$. By (3) the sign bit is
$$
\sum_{d\mid n} f_{u_d}(4t/h_d+u_d)
$$
because each prime in the factors $(3/u_d)$ occurs an even number of times. Likewise $\sum_{d\mid n}e(u_d)=0$ modulo two. By the divisor formula in Part II §3 this bit is exactly $H(4t)=j_T[4t:1]+j_T[4t/3:1]$. Indeed the odd lift at each denominator $u_d$ is unique modulo $2u_d$. Thus $H$ vanishes identically, contrary to the tripling obstruction. This argument needs no propagation of signs by the four-term relation.

For $M=1$ the remaining cases follow from $C_2=B$ and
$$
C_{2\cdot3^a}=V_{3^a}/V_{3^{a-1}}=V_{3^{a-1}}^2+3.
$$
For a positive integer $x$ the number $x^2+3$ is square exactly at $x=1$.


# Part IV. Higher powers of two with at most one factor of three

**Proposed extension.** For $B$ positive odd, $a\ge2$, $M$ coprime to six, including $M=1$, neither $C_{2^a M}$ nor $C_{3\cdot 2^a M}$ is square. Use the notation of Part III.

## Local descent

Let $r=2^{a-1}$, $U_j=F_{rj}/F_r$, $W_j=V_{rj}$. Both have recurrence with trace $A=V_r$ and determinant $+1$. For coprime odd positive $t,m$ we claim
$$
S(t,m)=\left(\frac{U_t}{o(W_m)}\right)\left(\frac{V_t}{o(F_m)}\right)
=\begin{cases}
(-1/t),&3\nmid m,\\
(2/B),&3\mid m.
\end{cases} \tag{1}
$$
Neither symbol vanishes. Modulo an odd common divisor of $U_t,W_m$ the recurrence matrix $D=\left(\begin{smallmatrix} A&-1\\1&0\end{smallmatrix}\right)$ has $D^{2t}=I$, $D^{2m}=-I$, impossible since $t$ is odd. For $V_t,F_m$ use $M_B^{2t}=I$ and $M_B^{2m}=-I$ in precisely the same way.

Write $\delta_j=[3\mid j]$. For odd $j$, $v_2(W_j)=v_2(F_j)=\delta_j$. We have $o(W_j)\equiv3\pmod4$ if $3\nmid j$ and $o(W_j)\equiv1\pmod4$ otherwise, and $o(F_j)\equiv1\pmod4$. Indeed $V_{rj}=V_{rj/2}^2-2(-1)^{rj/2}$, with $V_{rj/2}$ divisible by four for $r=2$ and $3\mid j$, and exactly twice an odd number for $r>2$ and $3\mid j$. These facts follow by induction from the odd trace valuations in Part III. For $3\nmid j$, $W_j\equiv3\pmod8$ when $r=2$ and $7\pmod8$ when $r>2$.

If $t>m$, replace $t$ by $|t-2m|$. The numerator $U_t$ changes sign modulo $W_m$ on subtracting $2m$ and changes sign again if the index is reflected. For $V_t$ the same changes modulo $F_m$ have trivial character. Thus both sides of (1) acquire the same multiplier.

If $m>t$, put $m'=|m-2t|$. Then $W_{m'}\equiv W_m\pmod{U_t}$ and $F_{m'}\equiv F_m\pmod{V_t}$ by the matrix powers above and odd-index reflection for $F$. When $3\mid t$, neither $m$ nor $m^\prime$ is divisible by 3. The two $W$ denominators agree modulo eight as above. The $F$ denominators are both 1 modulo four. Since $v_2(V_t)=2$, its 2-part is square. The 2-part of $U_t$ has unchanged character because the trace denominators agree modulo eight. Reciprocity on the odd numerator parts gives no change in either symbol. When $3\nmid t$ both numerators are odd. Reciprocity gives the ratio
$$
\frac{S(t,m')}{S(t,m)}
=\left(\left(\frac{-2}{U_t}\right)\left(\frac2{V_t}\right)\right)^{\delta_m+\delta_{m'}}.
$$
Indeed removing a factor two contributes the corresponding $(2/\cdot)$, and the reciprocity sign changes only at the first denominator. For $t\equiv1,5,7,11\pmod{12}$ we have $U_t\equiv1,-1,1,-1\pmod8$ by the odd-index polynomial in $A^2\equiv1\pmod8$ evaluated at $A=1$, while $V_t\equiv B,3B,-3B,-B\pmod8$. The parenthesis is $(2/B)(-1/t)$, as required. Descent to $m=t=1$ proves (1).

Now let $3\nmid m$ with $t$ still odd, $g=(m,t)$, $u=m/g$, $v=t/g$, and $B'=V_g(B)$. Applying (1) with $B',u,v$ gives
$$
\left(\frac{F_{rt}}{W_m}\right)
=\left(\frac{F_{rg}}{W_m}\right)\left(\frac{-1}v\right)
\left(\frac{V_v(B')}{F_u(B')}\right).
$$
The first factor is independent of $u$. Indeed $W_m\equiv V_{rg}\pmod{F_{rg}}$ since $M_B^{rg}$ is scalar with square $I$ there, and $W_m\equiv V_{rg}\pmod4$. Its value is
$$
\left(\frac{F_{rg}}{V_{rg}}\right)
=\left(\frac3g\right)(-1)^{a-2}\left(\frac{-2}{B'}\right).
$$
To check this, factor $F_{rg}=F_g F_r(B')$. Modulo $F_g$, $V_{rg}\equiv2(-1)^{r/2}$, giving $(2/F_g)=(3/g)$ by reciprocity. Write $r=2^k$. In $F_r(B')=B'\prod_{i=1}^{k-1}V_{2^i}(B')$ the $B'$ factor gives $(-2/B')$ since $V_r(B')\equiv2\pmod{B'}$. The trace factors $L_i=V_{2^i}(B')$ contribute $-(2/L_i)$ for $i<k-1$ and $(2/L_i)$ for $i=k-1$, because the final trace is $2$ modulo earlier traces and $-2$ modulo the last. All are $3\pmod4$, with $(2/L_1)=-1$ and $(2/L_i)=1$ for $i>1$. Thus their product is $(-1)^{k-1}$, including the empty product.

Finally $(-2/B')=(-2/B)(-1/g)$, and by Part II §1 and the shift by $u$ in Part III §2,
$$
\left(\frac{V_v(B')}{F_u(B')}\right)
=\left(\frac3u\right)(-1)^{f_u(v)+f_u(2v+u)}.
$$
Combining gives the particularly simple formula
$$
\boxed{\left(\frac{F_{rt}}{V_{rm}}\right)=
(-1)^{a-2}\left(\frac{-2}B\right)\left(\frac{-1}t\right)
\left(\frac3m\right)(-1)^{f_u(v)+f_u(2v+u)}}. \tag{2}
$$

## The extra factor of three

For a coefficient $B$ divisible by four and any odd positive $t,m$, one has
$$
\left(\frac{U_t}{o(W_m)}\right)=1. \tag{3}
$$
Now $A\equiv2\pmod{16}$, $W_m\equiv2\pmod{16}$ and $U_t$ is odd. The same descent works without corrections. In decreasing $t$ the sign is trivial since $W_m/2\equiv1\pmod4$, and in decreasing $m$ reciprocity gives $( (W_m/2)/U_t)$ with unchanged numerator modulo $U_t$. At equality $t=m=2l+1$, factor
$$
U_m=(U_{l+1}+U_l)(U_{l+1}-U_l).
$$
Modulo these factors $W_m/2$ is respectively $+1,-1$. Indeed $D^m$ is scalar there and its scalar is $U_{m+1}=U_{l+1}(A U_{l+1}-2U_l)$, so this follows from $U_{l+1}^2-AU_{l+1}U_l+U_l^2=1$. The second factor is $1\pmod4$ since $U_j\equiv j\pmod4$. This proves (3).

## The global symmetry

First suppose $M$ has at least two distinct prime factors. Let $n=\operatorname{rad}(M)$ and $w=M/n$. Replace $B$ by $V_w(B)$, still odd. As in Part III §3 the square classes being tested become $\prod_{m\mid n}V_{rm}$ and $\prod_{m\mid n}V_{rm}V_{3rm}$. In the first case take the character of $F_{rt}$ for all positive odd $t$. In the second take $F_{3rt}$ against the odd part of the product. The factors $o(V_{3rm})$ contribute a constant independent of $t$ by (3) applied to $V_3(B)$, since $F_{3rt}/F_{3r}$ gives the $U_t$ there. This constant is nonzero by the same matrix coprimality argument, and cancels by comparing $t$ with $n$.

In (2) the prefactors cancel over divisors because $n$ has at least two prime factors. By the divisor calculation of Part II §3 the summed exponents are $H_0(t)+H_0(2t)$, with $H_0(t)=j[t:1]+j[t/3:1]$ and $j=j_T$. In the paired case replace $t$ by $3t$. The odd arguments cover all residues, and at $t=n$ both bits vanish. Squareness therefore forces $H_0(2t)=H_0(t)$ everywhere.

By affine reduction, $H[c:d]=j[3c:d]+j[c:d]$ is invariant under doubling the first coordinate throughout the projective line. Thus $K[c:d]=j[c:d]+j[d:c]=j[c:d]+j[2c:d]$ is invariant under tripling either coordinate. Use the four-term equation as in Part II §4, now at
$$
(y,t),\quad (3y,t),\quad (C,L),\quad (C,3L),
\qquad C=t-3y,\quad L=t-y
$$
for an arbitrary projective pair $[t:y]$. All pairs are primitive, and the four-term equation includes zero coordinates by $j[1:1]=0$ and vanishing at the axes. The four right sides are
$$
j[L:t]+j[L:y],\quad j[C:t]+j[C:3y],\quad
j[L:y]+j[C:y],\quad j[3L:t]+j[C:t].
$$
Adding gives $H[C:3y]=H[L:t]$. Put $t=3(x+y)$. Thus $H$ is invariant under the matrices
$$
\operatorname{diag}(-1,1),\quad \operatorname{diag}(2,1),\quad
G=\begin{pmatrix}3&2\\3&3\end{pmatrix}.
$$

The group generated by $G$ and the scalings $-1,2$ is transitive on the projective line over any squarefree $n$ prime to 6. The following proof avoids a subgroup classification.

At a prime $p\ge7$, the diagonal subgroup is cyclic of even order $d>5$. Otherwise $d$ would divide four, forcing $p\mid15$. Write $P$ for the generated group in $\mathrm{PGL}_2(\mathbb F_p)$. There is no common fixed point or invariant pair even over the algebraic closure. A diagonal generator and its square each have only the axes as fixed points, while $G$ moves both axes off the axes.

If $p\nmid|P|$, every nonidentity element has exactly two fixed points over the algebraic closure. A repeated eigenline without scalarity would give a projective unipotent of order $p$. Count fixed-point incidences. Over the finitely many orbits with nontrivial stabilizer orders $e_i$, the count gives
$$
 \sum_i(1-1/e_i)=2-2/|P|.
$$
There must be two or three such orbits, since every summand is at least $1/2$ and $|P|\ge6$. Two force both stabilizers to have order $|P|$. With three, the largest order is at least $d$, since a diagonal fixed point occurs. The other two must both equal 2, as $1/2+1/3+1/6=1$ and the sum of reciprocals must exceed one. The largest stabilizer then has order $|P|/2$, giving an invariant pair. Both possibilities contradict the preceding paragraph.

Thus $p\mid|P|$. By Cauchy's theorem there is a projective element of order $p$, which acts on the $p+1$ rational points by a $p$-cycle and one fixed point, since the action is faithful. A conjugate moves this point, proving transitivity. At $p=5$, doubling cycles all nonzero finite points and $G$ takes each axis into that set.

For composite $n$ take its largest prime $p$. Lift an order-$p$ element from the $p$-projection and raise the lift to
$$
 \prod_{\ell\mid n,\ \ell<p}\ell(\ell^2-1).
$$
This exponent is prime to $p$, because all smaller primes are odd and $\ell+1<p$. It kills the smaller coordinates and preserves order $p$ at $p$. Conjugation by any element of the full group keeps the smaller actions trivial. The subgroup fixing the smaller coordinates therefore acts transitively at $p$. First move the smaller coordinates by induction and then adjust $p$. The Chinese remainder theorem identifies this product of projective lines with the required projective line.

Consequently $H$ is constant and hence zero at all positions by its value at the axis. This contradicts the tripling obstruction, as claimed.

## Prime powers in the odd part

For $M=p^j$ replace the coefficient by $V_w(B)$ with $w=p^{j-1}$ as before. Suppose $n=p>3$ and $L\in\{1,3\}$ is the factor of three in the original index. Write $P(t)$ for the Jacobi symbol of $F_{rLt}$ against the entire odd denominator product for $m=1,p$. For odd $t>0$, formula (2) of Part IV gives
$$
 P(t)=A(3/p)\,(-1)^{D(t)},\qquad
 D(t)=\begin{cases}
 0 & p\mid t,\\
 f_p(Lt)+f_p(2Lt+p)&p\nmid t.
 \end{cases}
$$
Here $A$ is independent of $t$. Indeed, the $m$-independent prefactors in (2) occur twice and $m=1$ always has reduced modulus 1. At $m=p$ the factor $(3/p)$ uses the original modulus even when the reduced modulus is 1. When $L=3$, the extra symbols at $o(V_{3rm})$ are constant by (3) applied to $V_3(B)$ after dividing the numerator by $F_{3r}$. All characters are nonzero by the matrix argument.

If the denominator product is a square, $P(t)=P(p)=1$. For use in Part V we also treat ordinary Fibonacci numbers when the denominator product is $p$ times a square, $p\ne5$, $p\equiv1\bmod4$ and the rank of $p$ is $2rL$ (the first positive index where $p$ divides the sequence). In this paragraph only, write $F_i$ for the ordinary Fibonacci numbers, so the test numerator after substitution is $F_{wrLt}/F_w$. Here $P(t)$ equals the Legendre symbol of the numerator modulo $p$. With $s=wrL$, the powers $\alpha^s,\beta^s$ of the ordinary Fibonacci roots of $X^2-X-1$ modulo $p$ are opposite since $w$ is odd, and their product is 1. Hence $(\alpha^s)^2=-1$ and $F_{st}/F_s\equiv(-1)^{(t-1)/2}\bmod p$. The denominators $F_s,F_w$ are units there. This gives $P(t)=P(p)$ in this case too. Therefore
$$
 f_p(v)=f_p(2v+p)
$$
for all odd lifts of units $v$, since $Lt$ ranges over every residue modulo $p$ on odd lifts. The comparison requires no evaluation of the constant $A$.

Now a **single pair of arguments** contradicts this identity. Write $p=2^s u\pm1$ with $s\ge2$ and $u$ odd, and put $k=2^{s-1}$. The recurrence matrix to the power $2k$ is $-I$ modulo $V_k$ by Cayley–Hamilton, so $F_p\equiv-1\pmod{V_k}$ since the matrix and its inverse both have off-diagonal entries 1. As $F_p\equiv1\bmod4$ and $V_k\equiv3\bmod4$, reciprocity gives $(V_k/F_p)=-1$. On the other hand
$$
 F_{2k+p}/F_{k+p}\equiv V_k\pmod{F_p}
$$
because the shifts by $p$ multiply by the same unit and $(k,p)=1$. Taking $v=k+p$, an odd lift, gives
$$
 f_p(k+p)=f_p(2k+3p)=f_p(2k+p).
$$
The last equality is periodicity modulo $2p$. The two shifted Fibonacci numbers therefore have equal Jacobi signs by the odd-index formula, giving $(V_k/F_p)=+1$, a contradiction. This includes both 5 and 17. It also supplies the nonconstancy test for the twice-odd argument.

Finally $M=1$ gives $C_{2^a}=V_r\equiv3\pmod4$ and, more generally, $C_{2^a3^b}=V_{r3^{b-1}}^2-3$ for $b\ge1$, strictly between squares since $V_{r3^{b-1}}\ge3$.


# Part V. New divisors of odd multiplicity in the Fibonacci sequence

We now take $B=1$. Sections 1–4 treat $a\le1,b\le1$ and the powers of 3. Section 5 completes all $b\le1$ and all $M=1$. We use the first-appearance convention of Theorem A.

## 1. Reduction

Write $N=2^\epsilon L M$ with $\epsilon=0,1$, $L=1,3$, $(M,6)=1$. Write $n=\operatorname{rad}(M)$, $w=M/n$ and $C_N=\prod_{d\mid N}F_{N/d}^{\mu(d)}$. For $M>1$ the odd and companion arguments show that $C_N$ is nonsquare. It is odd. For odd indices the only even $F_j$ occur at multiples of 3, there with valuation one. For even indices use $F_{2j}/F_j=V_j$ where $V_j$ denotes the Lucas companion. At odd $j$ divisible by 3 its valuation is two and at odd $j$ prime to 3 it is zero. These facts follow from the recurrence modulo eight. Constant valuations cancel over the divisor lattice of $n$.

For odd $q\mid C_N$, $q\ne5$, the order of the ratio of the two Fibonacci roots modulo $q$ is $N/q^{v_q(N)}$. This follows by reduction of the homogeneous cyclotomic polynomial since in characteristic $q$ the roots of $\Phi_{q^e u}$ have exact order $u$ for $(q,u)=1$. Indeed for $e>0$ reduce the ratio $\Phi_u(X^{q^e})/\Phi_u(X^{q^{e-1}})$ to get $\Phi_u(X)^{\varphi(q^e)}$, and for $e=0$ use separability of $X^u-1$. The order equals the first index of divisibility by $q$, and divides $q\pm1$ by Frobenius. Consequently $q$ can be an old prime only if it is the largest prime divisor of $N$. At 5 the roots coincide modulo 5. The homogeneous polynomial vanishes only when $N$ is a power of 5, since $\Phi_N(1)$ is 1 or the prime underlying a prime power. At a new prime the valuation in $C_N$ equals that in $F_N$.

Hence a counterexample must have
$$
 C_N=q y^2,\qquad q\mid M
$$
for an odd prime $q$. If $M=p^b$ and $q=p\ne5$, the order would be $1,2,3$ or $6$, impossible since $F_1,F_2,F_3,F_6$ have no such odd prime divisor. For $N=5^b$, $b\ge2$, put $v=5^{b-1}$. The quintuple-angle formula gives
$$
 C_N/5=5F_v^4-5F_v^2+1 .
$$
Modulo 131 the recurrence returns to $(0,1)$ at index 130. Powers of 5 from the first on cycle through $5,25,125,105$ modulo 130, giving $F_v=5,93,5,93$ modulo 131. The displayed expression is 119 or 31, both raised to power 65 give $-1$. At 5 itself the new prime is 5. For $M=1$ check 3 and 6 directly. For $N=3^b$, $b>1$, the nonsquare $V_{3^{b-1}}^2+1$ is odd and has no old odd prime since 3 first divides $F_4$.

From now on $g_0=n/q>1$ and $q\ge11$ since $g_0$ has a prime divisor at least 5 and $g_0\mid q\pm1$. In particular $q\equiv\pm1\bmod g_0$.

## 2. Positions with a factor of q

Keep $j=j_T$ from PS at level $n$. Set
$$
H(x)=j[x:1]+j[x/3:1],\qquad h(c,d)=j[3c:d]+j[c:d].
$$
Then $h(c,d)=H(3c/d)$ for unit $d$, using projective scaling. We have
$$
H(qx)=0\quad\text{for every }x.
$$
Indeed the divisor formula of Part II Section 3 pairs $d$ with $qd$ for each $d\mid g_0$. The reduced moduli for $qx$ are identical and the two reduced arguments differ by a factor $q\equiv\pm1\bmod d$. Each $f_m$ agrees at opposite arguments on odd lifts, and the $e(m)$ terms also agree.

## 3. Odd indices

Assume $\epsilon=0$. For a proper divisor $g$ of $n$ choose $a$ positive odd, prime to $(n/g)F_{Lwg}$, and set
$$
R_g(a)=F_{Lwga}/F_{Lwg}.
$$
The arithmetic identities of Part II Sections 3 and 5, **before assuming squareness**, give
$$
 (-1)^{H(Lga)+H(Lg)}=\left(\frac{R_g(a)}q\right). \tag{1}
$$
Indeed the product of the odd denominator parts represents the class of $C_N$ and the test numerator is coprime to all of them. In the case $L=3$ the sign contributions from the quotients with even recurrence coefficient are trivial.

Choose $a$ prime to $n F_{Lwq}$, odd, in any prescribed unit class modulo $n$. This is possible by CRT. Since $g_0>1$, the rank $LM/q^{v_q(M)}$ does not divide $Lw$ or $Lwq$. Thus these two Fibonacci denominators are units modulo $q$. Frobenius applied to the quotients of differences of powers gives
$$
 R_q(a)\equiv R_1(a)^q\pmod q.
$$
By Section 2 and (1) at $g=q$, this forces $H(La)=H(L)$, so $H$ is constant on units. In fact $H(1)=0$ by the divisor formula.

For $g=g_0$, instead, the rank divides $Lwg_0$. The matrix expansion in Part II Section 3 gives $R_{g_0}(a)\equiv a F_{Lwg_0+1}^{a-1}\bmod q$. Since $a$ is odd and these consecutive terms are coprime, (1) implies
$$
 H(Lg_0 a)=H(Lg_0)+\chi(a),\qquad
 (-1)^{\chi(a)}=\left(\frac aq\right).
$$
Here every nonzero class modulo $q$ is possible, again by CRT. Thus for $x$ with $(x,n)=g_0$ we have $H(2x)+H(x)=\chi(2)$, and the values of $H$ on this stratum are balanced between zero and one.


Write $K(x,y)=j[x:y]+j[y:x]$, and choose $t\equiv3\bmod g_0$ with $t\not\equiv0,1,3\bmod q$. Put $B=t-1$ and $C=t-3$. The quantities $t,B$ are units and $(C,n)=g_0$. Add the four equations of Part II Section 4 **without** assuming the corrections depend on gcd. They give
$$
 K(1,t)+K(3,t)+K(C,B)+K(C,3B)=h(C,3)+h(B,t).
$$
Here $j[C:3]+j[C:1]=h(C,3)$. The three unit-only corrections $h(B,t),h(1,t),h(t,3)$ vanish, so $K(1,t)=K(3,t)$. On the other hand
$$
 K(C,B)+K(C,3B)=h(C,3B)+h(2C,3B)=\chi(2),
$$
using $j[y:x]=j[2x:y]$. Consequently $H(C)=h(C,3)=\chi(2)$. As $t$ varies, $C$ assumes all but two of the $q-1$ residues on this stratum. This contradicts balance since $q\ge11$.

## 4. Twice odd indices

For $\epsilon=1$ use Section 3 of Part III before imposing squareness. The odd parts of the denominator factors represent the class $q$. With the same notation we obtain for every $t$
$$
 (-1)^{H(4Lt)}=\left(\frac{2V_{2Lwt}}q\right).
$$
All test symbols are nonzero by the local matrix argument. Replacing $t$ by $qt$ leaves the right side unchanged since $V_{qj}\equiv V_j^q\equiv V_j\bmod q$ by Frobenius. Section 2 kills the new left bit. Hence $H$ vanishes identically, contradicting the tripling obstruction. This finishes the claimed range of Sections 1–4.


## 5. Higher powers and small supports

First take $N=2^a LM$, $a\ge2$, $L=1,3$, $M>1$, $(M,6)=1$. Set $r=2^{a-1}$, $w=M/n$ and $B=V_w(1)$. The products in Part IV show $C_N$ is odd and $1\bmod4$. Indeed $V_{rwm}\equiv3\bmod4$ for $m\mid n$, while $V_{3rwm}/2\equiv1\bmod4$, and the same number of factors of two cancel between numerator and denominator. By nonsquareness in Part IV and the rank argument, only $C_N=qy^2$ remains to exclude, with $q\mid M$, $q\equiv1\bmod4$, and rank $2rLM/q^{v_q(M)}$. In particular $q\ne5$ and $q\nmid F_w$.

Apply the same Jacobi test as Part IV at odd positive $t$. Its numerator is
$$
 Z(t)=F_{rLt}(B)=F_{wrLt}(1)/F_w(1).
$$
All the symbols are nonzero. The sign to account for is $(Z(t)/q)$. If $n$ has at least two prime factors, the symbol product is $(-1)^{H(Lt)+H(2Lt)}$ up to a constant independent of $t$, exactly as calculated in Part IV before using squareness. By Frobenius, $Z(qt)\equiv (5/q) Z(t)\bmod q$ using the ordinary Fibonacci roots and $\sqrt5$. Thus $(Z(qt)/q)$ and $(Z(t)/q)$ are equal, since $-1$ is a square. The pairing of Section 2 applies unchanged, as $n/q\mid q\pm1$. Comparing $t$ and $qt$ therefore gives $H(Lt)=H(2Lt)$ everywhere, the same contradiction as in Part IV.

If $n=q$, the rank is $2rL$ and all the hypotheses of the inherited-prime argument at the end of Part IV hold. Its direct comparison with $t=q$ gives the contradiction.

Finally let $N=2^a3^b$ with $a\ge2$. For $b=0$ use $V_r\equiv3\bmod4$. For $b>0$ we have $C_N=V_{r3^{b-1}}^2-3$. Only 2 and 3 could be old. If $b=1$ then $C_N/2\equiv3\bmod4$ and 3 can occur only at $a=2$, since its rank is 4. This leaves exactly $N=12$ where $F_{12}=144$. For $b>1$ the factor is odd and strictly between squares. Again only $a=2$ permits 3. Here $V_{2\cdot 3^{b-1}}$ is divisible by 3 by tripling from $V_2=3$, so $C_N/3\equiv-1\bmod3$ and is nonsquare. When $a=1,b>1$, $C_N=V_{3^{b-1}}^2+3$ is odd and between squares, and 3 cannot occur since its rank is 4. This completes the range stated at the beginning of Part V.


# Part VI. Local characters at two successive powers of three

These arithmetic lemmas for mixed multiples of nine use the normalization in Part II, Part III, Part IV and PS, §§3–4. All character symbols have odd positive denominator. Write $o(z)$ for the odd part of a positive integer. Congruences involving rationals are at the prime two.

Let $b\ge2$, $n>1$ squarefree and coprime to six, $N=3^b n$. Use the Fibonacci and trace sequences $F_j=F_j(B),V_j=V_j(B)$ with any odd positive coefficient $B$. For example, if the original index is $2^\alpha 3^b M$ with $(M,6)=1$, take $n=\operatorname{rad}(M)$, $w=M/n$, $B=V_w(1)$, so that $F_j(B)=F_{wj}(1)/F_w(1)$ and $V_j(B)=V_{wj}(1)$.

Write $j_L=j_{T,L}$ for the projective doubling bit of PS at level $L$. Define
$$
 H(x)=j_N[x:1]+j_{N/3}[x:1]\pmod2,
 \qquad \mathcal I=\{3^b d,\ 3^{b-1}d:d\mid n\}.
$$
The following identities hold before imposing any square-class hypothesis.

* For $t=ga$ positive odd, $3\nmid t$, $g=(t,n)$ and $(a,F_g)=1$,
$$
 \prod_{m\in\mathcal I}\left(\frac{F_t/F_g}{o(F_m)}\right)
 =(-1)^{H(t)+H(g)}. \tag{1}
$$
* For positive $t$ with $3\nmid t$,
$$
 \prod_{m\in\mathcal I}\left(\frac{V_{2t}}{o(V_m)}\right)
 =(-1)^{H(4t)}. \tag{2}
$$
* For odd positive $t$ with $3\nmid t$, $r=2^k$ and $k\ge1$,
$$
 \prod_{m\in\mathcal I}\left(\frac{F_{rt}}{o(V_{rm})}\right)
 =(-1)^{H(t)+H(2t)}. \tag{3}
$$

In (1) every residue $t\bmod N$ prime to three is available. For prescribed $t\bmod N$ the quotient $a=t/g$ is prescribed modulo $N/g$ and prime to that modulus. Use CRT to make it odd, positive and prime to $F_g$ as well. This works also for $g=n$.

The denominators in (1)–(3) give the square class of the primitive factor at the original index with $\alpha=0$, $\alpha=1$ and $\alpha=k+1$ respectively, by the Möbius product and $F_{2j}=F_jV_j$. The constant $F_w(1)$ in the odd case cancels. Powers of two cancel as the valuations of $F_m,V_m,V_{rm}$ for $m\in\mathcal I$ are respectively $1,2,1$ by the trace formulas in Parts III and IV.

## A paired floor identity

For odd $m$ put
$$
 Q_m(x)=s(x,m)-s(x/2,m),\qquad
 f_m(a)=\sum_{m/6<i\le m/3}\big(\lfloor ai/m\rfloor+\lfloor 2ai/m\rfloor\big)\pmod2 .
$$
Division in the Dedekind sum is modular. For unit arguments $Q_m(x)$ is integral at two since $m Q_m(x)=J_m(x)$ in PS. We use $Q_1=0$ and write $\Delta_a R(a)=R(a)-R(1)$. For all odd $u,a>0$ with $(a,3u)=1$,
$$
 2f_{3u}(a)\equiv-\Delta_a\big(Q_{3u}(a)-Q_u(a)\big)-2[a\equiv-1\bmod3]\pmod4. \tag{4}
$$

To prove (4), let $m=3u$. For a multiplier $x$ let $A_m(x)$ consist of those $1\le i\le(m-1)/2$ with $xi\bmod m>m/2$, and write $N_m(x)=|A_m(x)|$. The endpoint $i=u$ in $f_m$ contributes zero modulo two since $\lfloor a/3\rfloor+\lfloor 2a/3\rfloor=a-1$ is even. The remaining interval is exactly $A_m(3)$. The two floors give the membership bits for $A_m(a/2),A_m(a)$ plus $i$ modulo two, as in Part II. Subtracting the value at 1 removes the sum of $i$ since $f_m(1)=0$.

For a unit $x$ we have
$$
 2|A_m(x)\cap A_m(3)|
 =N_m(x)+N_m(3)-N_m(3/x)-[x\equiv-1\bmod3].
$$
Indeed multiplying by $x$ permutes opposite pairs. The symmetric difference counts $N_m(3/x)$ except at $i=u$, where $3i=0$ modulo $m$ and the extra count is precisely the indicator displayed. Also
$$
 N_m(3/x)=\frac{u-1}{2}+N_u(1/x)=\frac{u-1}{2}+N_u(x).
$$
The first equality uses one complete period modulo $u$ followed by a half period, the second the inverse permutation. Subtract the intersection formulas at $x=a$ and $x=a/2$, then subtract their value at $a=1$. The subtraction of the two intersection counts after doubling is equivalent to addition modulo four. The indicators give $-2[a\equiv-1\bmod3]$, since halving swaps both unit classes modulo three. Finally for odd $v$ and units $x$, PS §3 gives
$$
 N_v(x)\equiv v^2(s(1,v)-s(x,v))\pmod4.
$$
Using $v^2\equiv1\bmod4$ on these integral differences proves (4).

Taking the difference of (4) at $3u$ and $u$ gives
$$
 2(f_{9u}(a)+f_{3u}(a))\equiv
 -Q_{9u}(a)+2Q_{3u}(a)-Q_u(a)\pmod4 . \tag{5}
$$
Indeed the indicators cancel, and $Q_v(1)=(v^2-1)/(24v)$ by PS, so
$$
 Q_{9u}(1)-2Q_{3u}(1)+Q_u(1)=\frac{9u^2-1}{54u}\equiv0\pmod4.
$$

## Conversion to the two projective bits

For $3\nmid x$, $d\mid n$, put $h=(x,d)$, $z_d=x/h$, $m_d=3^b d/h$. Choose $a_d$ to be any positive odd lift of $z_d\bmod m_d$. Then
$$
 \boxed{H(x)=\sum_{d\mid n}\big(f_{m_d}(a_d)+f_{m_d/3}(a_d)\big)\pmod2.} \tag{6}
$$
In particular $H(1)=0$. The same odd lift works at both levels, since the larger modulus is an odd multiple of the smaller one.

Here are the details, including the comparison of $D$ and $T$ for a repeated prime. Let $L=3^\beta n$ with $\beta\in\{b,b-1\}$. For $e=0,1$ and $d\mid n$ write $v=3^{\beta-e}d$, $h=(x,v)=(x,d)$, $l=v/h$, $\lambda=(-1)^e\mu(n/d)$. By inclusion-exclusion the numerators of the two doubling bits at $[x:1]$ are
$$
 2j_{D,L}(x)\equiv\sum_{e,d}\lambda\frac L l J_l(z_d),
 \qquad
 2j_{T,L}(x)\equiv\sum_{e,d}\lambda h J_l(z_d)\pmod4,
 \quad J_l(z)=lQ_l(z).
$$
Indeed in the unrestricted sawtooth sum at $v$ the first argument has period $l$, and summing the second over the $h$ lifts gives the sawtooth at $l$. For cotangents the corresponding sum gives $h$ times the cotangent by multiplication, including zero at integral arguments by oddness. The same calculation holds after scaling $x$ by $1/2$, equivalent by unit scaling to doubling the second entry.

The parity of $J_l$ is $E(l)=[l\equiv\pm3\bmod8]$ by PS. The parity of each numerator vanishes as $E(l)$ is affine in the divisor choices, which number at least two independent binary variables. Since $(L/l-h)/2\equiv\ell(L/v)\bmod2$, with $\ell(y)=[y\equiv3\bmod4]$,
$$
 j_{D,L}(x)+j_{T,L}(x)=\sum_{e,d}\ell(3^e n/d) E(3^{\beta-e}d/h)\pmod2 .
$$
The right side is independent of $\beta$. Increasing $\beta$ by one adds the sum of the linear function $\ell(3^e n/d)$ over the same cube, which is zero. Thus $H(x)=j_{D,N}(x)+j_{D,N/3}(x)$.

Use the $D$ formulas now in the form
$$
 2H(x)\equiv N\sum_{d\mid n}\mu(n/d)
 \left(Q_{m_d}(z_d)-Q_{m_d/3}(z_d)
 +\frac13\big(Q_{m_d/3}(z_d)-Q_{m_d/9}(z_d)\big)\right)\pmod4.
$$
Since $1/3\equiv-1\bmod4$, the expression inside parentheses is a second difference. These second differences are even individually by (5), so their odd weights disappear modulo four. This proves (6).

## Odd indices

For $m=3^\beta d\in\mathcal I$, $h=(g,d)=(t,m)$, $v=g/h$, $u=m/h$, put $A=V_h(B)$, which is odd since $3\nmid h$. Write $U_j=F_j(A)=F_{hj}(B)/F_h(B)$. We have
$$
 F_t/F_g=U_{va}/U_v,\qquad F_m=F_h U_u .
$$
The test ratio is coprime to $F_g$ by the matrix expansion in Part II, and $(F_t,F_m)=F_h$, so it is coprime to $F_m$. The factors $F_h$ in the denominators cancel in pairs for the two choices of $\beta$. Here $v$ and $va$ are prime to $u$ since $(t,m)=h$ and $g$ divides $t$. The remaining signs have bits $f_u(va)+f_u(v)$ by Part II §1. Summing and using (6) yields (1).

## Twice an odd index

For any odd $m$ divisible by three, $3\nmid t$, set $h=(t,m)$, $u=m/h$, $v=t/h$. We claim
$$
 \left(\frac{V_{2t}}{o(V_m)}\right)=(-1)^{f_u(4v+u)}. \tag{7}
$$
By replacing $B$ by $V_h(B)$ we may take $h=1$. Write $m=3z$. The trace polynomial for odd $z$ starts with $zX$ and has all remaining terms divisible by $X^3$, while the corresponding Fibonacci polynomial starts with 1 and has all remaining terms divisible by $X^2$. Since $4\mid V_3(B)$,
$$
 o(V_m)\equiv z\,V_3(B)/4,\qquad o(F_m)\equiv (B^2+1)/2\pmod8.
$$
Checking the odd classes of $B$ modulo eight gives
$$
 \left(\frac{-1}{V_3(B)/4}\right)=\left(\frac{-2}B\right),
 \qquad \left(\frac2{o(F_m)}\right)=\left(\frac2B\right).
$$
In particular $(-1/o(V_m))(-1/m)=-(-2/B)$. Formula (1) of Part III now gives
$$
 \left(\frac{V_{2t}}{o(V_m)}\right)\left(\frac{F_{4t}}{o(F_m)}\right)
 =\left(\frac2B\right).
$$
For any integer $j$ the shift $F_{j+m}\equiv F_{m+1}F_j\bmod F_m$ multiplies the character by $(2/o(F_m))$, since $F_{m+1}^2\equiv-1\bmod F_m$ and each odd prime dividing $F_m$ is $1\bmod4$. The shift at $j=4t$ and Part II §1 give (7). Using (6) at $x=4t$ proves (2).

## Higher powers of two

Use formula (1) of Part IV with the corrected descent in its proof. When $3\mid t$ in that descent, the two odd Fibonacci denominators before and after an index shift by $2t$ agree modulo four. This suffices since the corresponding numerator $V_t$ has 2-adic valuation two. Agreement modulo eight can fail, as $F_7(1)=13$ and $F_1(1)=1$ show. The trace denominators still agree modulo eight.

Keep the notation of (7), with $t$ now odd, $r=2^k\ge2$. We claim
$$
 \left(\frac{F_{rt}}{o(V_{rm})}\right)
 =(-1)^{[r>2]+f_u(v)+f_u(2v+u)}. \tag{8}
$$
Apply formula (1) of Part IV to the odd coefficient $A=V_h(B)$ and coprime $v,u$. Its right side is $(2/A)$. The second factor on the left is
$$
 \left(\frac{V_v(A)}{o(F_u(A))}\right)
 =\left(\frac2A\right)(-1)^{f_u(v)+f_u(2v+u)}
$$
by $F_{2v}=F_v V_v$ and the shift just proved. Thus the first factor there, with numerator $F_{rt}/F_{rh}$, gives precisely the two floor bits.

It remains to evaluate the character of $F_{rh}$. By $4\mid V_m$ and repeated doubling, $P=o(V_{rm})=V_{rm}/2\equiv1\bmod8$. The number $F_{rh}$ is odd. By reciprocity we need $(P/F_{rh})$. Factor
$$
 F_{rh}=F_h\prod_{i=0}^{k-1}V_{2^i h}.
$$
Modulo $F_h$ the recurrence matrix to the power $2h$ equals $-I$, giving $P\equiv(-1)^{r/2}$ since $m/h$ is odd. Its symbol is $+1$ since $F_h\equiv1\bmod4$. Modulo $V_h$ the same matrix power equals $I$, giving $P\equiv1$. For $1\le i\le k-1$, the matrix to power $2^{i+1}h$ equals $-I$ modulo $V_{2^i h}$. Thus $P\equiv1$ except at $i=k-1$, where $P\equiv-1$. This last trace is $3\bmod4$ when $k>1$. The remaining sign is therefore $(-1)^{[r>2]}$, proving (8). The fixed signs cancel over the two layers and (6) gives (3).

\clearpage

# Part VII. The two adjacent powers of three

## 1. Statement and strategy

Write $F_0=0,F_1=1,F_{j+2}=F_{j+1}+F_j$ and $V_j=F_{j-1}+F_{j+1}$ for the Lucas companion. Put $C_N=\prod_{d\mid N}F_{N/d}^{\mu(d)}$. Here $\mu$ denotes the Möbius function.

**Proposed theorem.** Let
$$
 N=2^a3^bM,\qquad a\ge0,\quad b\ge2,\quad M>1,\quad (M,6)=1.
$$
There is a prime not dividing $N$ occurring to odd multiplicity in $C_N$. Equivalently in this range, $F_N$ has a prime of odd multiplicity that divides no earlier positive-index Fibonacci number.

Write $n=\operatorname{rad}(M)$, $w=M/n$, $L=3^b n$ and $l=L/3$. We keep the full power of 3 while passing from $M$ to its radical. Removing that power too early changes the recurrence coefficient to an even one and loses the sign information.

We shall obtain a function $H$ with values in $\mathbb F_2$ on projective pairs modulo $L$. Three features drive the proof.

1. Testing against Fibonacci and Lucas values gives a doubling symmetry of $H$ only where both coordinates are prime to 3.
2. The four-term relation propagates this symmetry to vanishing on that set. At the other positions the adjacent edges of a rational path cancel in pairs.
3. This would force a square root of a modular unit to have bounded Fourier denominators. The unit comes from two adjacent levels. Removing explicit square factors reveals an odd coefficient that makes this impossible.

## 2. Projective bits at nonsquarefree levels

We use Sections 3–5 of the background supplement PS. We give the extensions needed here. In all congruences of rationals modulo powers of two we work in $\mathbb Z_{(2)}$. A projective pair $[c:d]$ modulo $m$ satisfies $(c,d,m)=1$ and is taken up to simultaneous unit scaling. Use $m=L$ or $l$.

Let $((x))$ be the fractional part minus $1/2$ off the integers, zero at integers. Let $C(x)=\cot(\pi x)$ off the integers and zero at integers. Write $s(t,u)=\sum_{x\bmod u}((x/u))((tx/u))$. Define
$$
\begin{aligned}
D_m(c,d)&=m\sum_{x\bmod m}^{*}((cx/m))((dx/m)),\\
T_m(c,d)&=\varphi(m)/4+\tfrac14\sum_{x\bmod m}^{*}C(cx/m)C(dx/m),\\
j_{Z,m}(c,d)&=\big(Z_m(c,d)-Z_m(c,2d)\big)/2\bmod2,\qquad Z=D,T.
\end{aligned}
$$
Stars impose the unit condition. Put
$$
 H(c,d)=j_{T,L}(c,d)+j_{T,l}(c,d),\qquad H(t)=H(t,1).
$$

**Divisor calculation.** Write $Q_u(x)=s(x,u)-s(x/2,u)$ at unit arguments and $J_u=uQ_u$, setting $J_1=0$. As in PS Section 3, $J_u$ is integral at two with parity $e(u)=[u\equiv\pm3\bmod8]$. Put $\ell(u)=[u\equiv3\bmod4]$. For $v\mid m$ set
$$
 A=(c,v),\quad B=(d,v),\quad u=v/(AB),\quad y=(c/A)/(d/B)\bmod u .
$$
The numerators before division by two in the definitions of $j_{D,m}$ and $j_{T,m}$ are respectively
$$
 \sum_{v\mid m}\mu(m/v)(m/u)J_u(y),\qquad
 \sum_{v\mid m}\mu(m/v)AB J_u(y).
$$
Indeed, inclusion-exclusion first sums over all residues modulo $v$. Above a fixed residue modulo $u$ the lifts modulo $Bu$ and $Au$ are independent since $(A,B)=1$, even if either shares a prime with $u$. Sawtooth distribution gives multiplier one and cotangent distribution gives $AB$. In the first argument the resulting multiplier of the variable is $c/A$, in the second it is $d/B$. Now apply the finite Fourier formula of PS Section 4.

Each numerator is even. On the support of $\mu(m/v)$ the exponent of each $p\mid m$ drops by a bit $x_p$. The parity $e(u)$ is affine in these bits since each prime contributes only its own exponent. The sum vanishes as there are at least two primes. Subtracting the numerators and dividing by two gives the sum of $\ell(m/v)e(u)$ over these choices. This is zero with three or more primes. For $m=3^k p$ with $p>3$ prime it equals
$$
 \ell(p)e(3)[3^k\nmid cd]+\ell(3)e(p)[p\nmid cd]. \tag{1}
$$
In fact the coefficient of $x_p$ in $e(u)$ is $e(p)$ when the exponent of $p$ in $cd$ is smaller than its exponent in $m$, and zero otherwise. Only the mixed term survives summation. On $3\nmid cd$ the corrections for $L,l$ agree. Thus either type of bit gives the same $H$ there.

**Affine reduction.** On $3\nmid cd$ put $a_0=(c,n), b_0=(d,n)$ and write $c=a_0 u_0$, $d=b_0 v_0$ with $u_0,v_0$ units modulo $L$, choosing representatives by CRT. In the $D$ divisor formula replace $B$ by $b_0/B$. As in PS Section 4 this gives
$$
 D_m(c,d)=\mu(b_0)D_m(a_0 b_0 y,1),\qquad
 y\equiv u_0/(b_0 v_0)\pmod{m/(a_0 b_0)}.
$$
Indeed a divisor originally $ABu$ becomes $A(b_0/B)u$, and the reduced ratio is unchanged. One unit $y$ works at both levels. Hence $H(c,d)=H(a_0 b_0 y)$, with doubling of $c$ corresponding to doubling of the affine argument.

**Four terms.** Each $j=j_{T,m}$ is even under either negation, vanishes on the axes, and satisfies
$$
 j(d,c)=j(2c,d),\qquad
 j(c,d)+j(d,c)+j(c-d,d)+j(c-d,c)=0.
 \tag{2}
$$
The first identity uses symmetry of $T$ and unit scaling. The cotangent identity of PS Section 4 proves the second without needing squarefreeness when the three entries are nonzero modulo $m$. At a zero entry it holds as well, since $j(1,1)=0$. Indeed
$T_m(1,1)=2T_m(1,2)=m^2\prod_{p\mid m}(1-p^{-2})/12$
by inclusion-exclusion in the cotangent-square sum, and this quantity has 2-adic valuation at least four. Thus (2) holds for $H$, and $H(1)=0$.


## 3. Why doubling symmetry on the positions prime to three is impossible

Suppose that
$$
 H(2t)=H(t)\qquad(3\nmid t). \tag{3}
$$
For $3\nmid cd$ the affine reduction gives $H(2c,d)=H(c,d)$, hence $H(c,d)=H(d,c)$. At $(c,d)=(t+1,t)$ with $t\equiv1\bmod3$, (2) now yields $H(t+1)=H(t)$. On the residue class $1\bmod3$ the function is invariant under $t\mapsto-2t$ and $t\mapsto-t-1$. Conjugate the second map by the first to obtain $t\mapsto-t+2$. Composition gives translation by 3, transitive on that class. Since $H(1)=0$ and negation preserves the bit, we have
$$
 H(c,d)=0\qquad(3\nmid cd). \tag{4}
$$
This uses affine reduction once more.

If $3\mid c$ and $3\nmid d$, apply (2) at $(c+d,d)$ to get
$$
 H(c,d)=H(c,d+c).
$$
Also $H(d,c)=H(2c,d)$ is unchanged under $d\mapsto d+2c$, hence under $d\mapsto d+c$ by iteration since $L$ is odd. Thus both orientations are unchanged when the neighboring coordinate is negated or shifted by a multiple of $c$.

### Summing along a path

Write $\Gamma(h)$ for the principal congruence subgroup of level $h$. For $G=\left(\begin{smallmatrix}a'&b'\\ C'&d'\end{smallmatrix}\right)\in\Gamma(2L)$ with $C'>0$ take the decreasing unimodular path from infinity to $a'/C'$ of PS Section 5. Denote its primitive columns by $(a_i,c_i)$, $0\le i\le k$, starting at $(1,0)$. Adjacent determinants are 1. Subdividing edges with two odd numerators by their sum gives alternating numerator parity, so $k$ is even. Halving the fractions in lowest terms doubles just the denominator at the odd numerator on each edge. This gives another unimodular path ending at $a'/(2C')$.

Let $Y_m=\sum_i D_m(c_{i-1},c_i)$ over the edges, and let $Y'_m$ use the halved path. On each edge, $(Y_m-Y'_m)/2$ receives the bit $j_{D,m}$ with doubled denominator in the second slot. Replacing $D$ bits by $T$ bits preserves this sum modulo two. For (1), each condition $[p^h\nmid c_{i-1}c_i]$ equals $1+[p^h\mid c_{i-1}]+[p^h\mid c_i]$ modulo two by coprimality. Interior terms occur twice, both endpoints are divisible by $p^h$, and $k$ is even.

Consequently the combined sum for $L,l$ receives the oriented $H$ on each edge. Edges with both denominators prime to three vanish by (4). Every other edge has exactly one endpoint divisible by three. At the outer endpoints the contribution is zero because their denominators vanish modulo $L$. At an interior vertex with $3\mid c_i$, the two neighbors have equal numerator parity, so their contributions use the same orientation relative to $c_i$. Their denominators satisfy $c_{i+1}=-c_{i-1}+b_i c_i$ with $b_i$ an integer. The two values agree by the shift and negation rules just proved. Hence
$$
 (Y_L-Y'_L)+(Y_l-Y'_l)\equiv0\bmod4. \tag{5}
$$


### The path congruence and contradiction

Use $f_m^*=\varphi(m)$, and put
$$
 S_m(a',C')=\sum_{r\mid m}\mu(m/r)s(a',C'/r).
$$
In PS Section 5 the exact cone identity before the Bernoulli simplification is
$$
 Y_m=m(S_m(a',C')-f_m^*s(a',C'))+
 m f_m^*(k-1)/4+\sum_{i=1}^{k-1} b_i(m/2)(h_m(c_i)-f_m^*/6).
$$
The cone derivation uses only inclusion-exclusion for unit shifts and $m\mid C'$, so applies at both levels. Here $h_m(c)$ is the sum of $B_2(\{cx/m\})$ over units, with $B_2(t)=t^2-t+1/6$. At $s=m/(c,m)$, summing equally over units modulo $s$ gives
$$
 h_m(c)=\frac{\varphi(m)}{\varphi(s)}\frac{\prod_{p\mid s}(1-p)}{6s}
 =\frac{\varphi(m)}6\frac{\mu(\operatorname{rad}s)\operatorname{rad}s}{s^2}.
$$
The interior coefficients vanish modulo four. Indeed the difference of the last fraction $\mu(\operatorname{rad}s)\operatorname{rad}s/s^2$ from one is even, sufficient if $8\mid\varphi(m)$. Otherwise $m$ has exactly two distinct prime factors, both $3\bmod4$, so the fraction is $1\bmod4$ and $4\mid\varphi(m)$.

Put $G'= \left(\begin{smallmatrix}a'&b'/2\\ 2C'&d'\end{smallmatrix}\right)$ and $R_m(G)=-12(S_m(a',C')-f_m^*s(a',C'))$. Thus
$$
 m(R_m(G)-R_m(G'))\equiv -12(Y_m-Y'_m)\pmod {16}.
$$
Each difference of $Y$ is even in $\mathbb Z_{(2)}$, so the corresponding difference of $R$ is divisible by 8. Odd weights and signs on those differences are immaterial modulo 16. By (5),
$$
 R_L(G)-R_L(G')-R_l(G)+R_l(G')\equiv0\pmod{16}.
$$

Let $\eta$ be Dedekind's eta function, and use canonical additive logarithms as in PS. Put
$$
 V_m^*(z)=\left(\frac{\eta(z/2)}{\eta(z)}\right)^{\varphi(m)}
 \prod_{r\mid m}\left(\frac{\eta(rz)}{\eta(rz/2)}\right)^{\mu(m/r)},\qquad Z=V_L^*/V_l^* .
$$
To see directly that each $R_m$ is integral, write $C=C^\prime$, $a=a^\prime$ and put $D_C(a)=12C s(a,C)$ (local notation for a one-variable quantity). For $(a,C)=1$ this is an integer congruent to $a+a^{-1}\pmod C$. Reduce $a$ to $0<a<C$ when $C>1$ and induct from $C=1$. Reciprocity gives
$$
 D_C(a)=-3C+(a^2+C^2+1-C D_a(C))/a.
$$
The induction congruence makes the division exact, and reduction modulo $C$ gives the claim. Therefore $C R_m(G)=\varphi(m)D_C(a)-\sum_{r\mid m}\mu(m/r)rD_{C/r}(a)$ is divisible by $C$ since $\sum r\mu(m/r)=\varphi(m)$. The same applies after halving. A multiple of 16 in the four-term difference now changes $\frac32\log Z$ by an integer multiple of $2\pi i$.

The logarithmic transformation formula gives the change in $\log Z$ as $\pi i/12$ times $R_L(G)-R_L(G^\prime)-R_l(G)+R_l(G^\prime)$. Thus $W=\exp(3\log Z/2)$ is invariant on $\Gamma(2L)$, including $C'<0$ by inversion and $C'=0$ by the cancellation of leading exponents. As in PS Section 5, $W^{16}=Z^{24}$ is a weight-zero product of rational dilations of the modular discriminant, giving meromorphy at the cusps. The rational Fourier expansion of $W$ must have bounded denominators by the congruence modular form argument there.

For clarity about the first relevant coefficient, put $X=\exp(\pi i z)$ and $P(X)=\prod_{j\ge1}(1+X^j)$. After the leading exponentials cancel,
$$
 Z=P(X)^{\varphi(l)-\varphi(L)}
 \frac{\prod_{r\mid L}P(X^r)^{\mu(L/r)}}{\prod_{r\mid l}P(X^r)^{\mu(l/r)}} .
$$
The exponent of the first factor is even. Remove its contribution from $W$ by multiplying by an integral power of $P(X)$, which preserves bounded denominators. The remaining quotient in $Z$ is a series in $Y=X^{3^{b-2}}$ with integral coefficients, constant 1 and linear coefficient $-\mu(3n)=\pm1$. Indeed the first denominator term occurs at $r=3^{b-2}$ and the numerator starts three times as late. Its cube has odd linear coefficient. In the square root of that cube the coefficient of $Y^j$ has valuation $-j-v_2(j!)$, by strict decrease of the binomial valuations and uniqueness of the lowest-valuation summand. This contradicts bounded denominators since $Y$ is a positive integral power of the local parameter. Therefore (3) is impossible.


## 4. The ordinary square and inherited-prime cases together

Let $\alpha,\beta=(1\pm\sqrt5)/2$. The rank of an odd prime $p\ne5$ means the least $j>0$ with $p\mid F_j$, equivalently the order of $\alpha/\beta$ in $\mathbb F_{p^2}$. It divides $p-1$ or $p+1$ by Frobenius. If $p\mid C_N$ then its rank is $N/p^{v_p(N)}$ by reducing the homogeneous cyclotomic polynomial. Thus at most the largest prime divisor of $N$ can be an inherited odd prime. The discriminant prime 5 cannot divide $C_N$ here because the roots coincide modulo 5 and $\Phi_N(1)=1$ when $N$ has more than one distinct prime factor. The prime 2 has valuation zero by the paired valuations in Part VI.

Suppose there were no new prime to odd multiplicity. Then $C_N$ is a square or is $q$ times a square for one prime $q\mid n$. In the latter case $q\ne5$ and
$$
 r_q=N/q^{v_q(N)},\qquad L/q\mid r_q,\qquad q\equiv\pm1\pmod {L/q}.
 \tag{6}
$$
There is one more detail for $a\ge2$. All $V_{2^{a-1}w m}$ with $m\in\mathcal I=\{3^b d,3^{b-1}d:d\mid n\}$ have valuation one at 2 and odd part $1\bmod4$. For $a=2$ use $V_{2j}=V_j^2+2$ with odd $j$ divisible by three and $4\mid V_j$. Further doublings use $V_{2j}=V_j^2-2$ at even $j$, so the residue remains 2 modulo 8. Thus $C_N\equiv1\bmod4$ and any inherited $q$ in this case satisfies $q\equiv1\bmod4$.

**A zero forced by the rank.** For $3\nmid t$ we have
$$
 H(qt)=0\quad\text{in the inherited-prime case}. \tag{7}
$$
To see this take an odd lift of $t$ modulo $L$. The paired floor formula of Part VI gives $H(x)$ as the sum over $d\mid n$ of
$$
 f_{3^b d/h}(x/h)+f_{3^{b-1}d/h}(x/h),\qquad h=(x,d),
$$
where $f_m$ is the Jacobi floor bit, invariant under negation and period $2m$ at the permitted arguments. For $x=qt$, pair $d$ with $qd$ for $d\mid n/q$. The gcds are $h$ and $qh$, the reduced moduli are identical, and the two arguments differ by a factor $q$. By (6) each modulus divides $L/q$ and the multiplier is a sign, also modulo twice that modulus since $q$ is odd. The two terms cancel. This includes $n=q$.

### Applying the local characters

The three product identities in Part VI use coefficient $V_w(1)$, so their Fibonacci term at $i$ is $F_{wi}/F_w$ in ordinary notation and the trace is $V_{wi}$. Each denominator product represents the class of $C_N$. Thus each right-hand sign must be $+1$ for a square. For $q$ times a square it must be the quadratic character of the test numerator modulo $q$. All symbols are nonzero.

**Odd $N$.** For $g\mid n$ take a positive odd $z$ prime to $(L/g)F_{wg}$, and use numerator $R_g(z)=F_{wgz}/F_{wg}$. Its product of symbols is
$$
 (-1)^{H(gz)+H(g)} .
$$
For any prescribed $3$-unit $t\bmod L$ with $(t,n)=g$, the choice $gz\equiv t\bmod L$ is available by CRT. A square therefore makes $H(t)$ depend only on $g$.

For an inherited prime and $q\mid g$, (7) already gives $H(gz)=H(g)=0$. Otherwise require $z$ also prime to $F_{wqg}$, still possible because the prescribed class is a unit modulo $L/g$. The rank $r_q$ is divisible by 3, so $q$ divides neither denominator. Frobenius applied to the quotients of differences of powers gives
$$
 R_{qg}(z)\equiv R_g(z)^q\pmod q.
$$
The test at $qg$ has sign $+1$ by (7), hence so does the test at $g$. Again $H(t)$ depends only on $(t,n)$ on the positions prime to 3. This implies (3), impossible.

**Exactly one power of two.** The test with numerator $V_{2wt}$ has sign $(-1)^{H(4t)}$ for every positive $t$ prime to 3. In the inherited case $V_{2wqt}\equiv V_{2wt}\bmod q$ by Frobenius. Replacing $t$ by $qt$ gives positive sign by (7), so all signs are positive in both cases. This forces (3).

**Higher powers of two.** Put $r=2^{a-1}$. For positive odd $t$ prime to 3, the test with numerator $F_{wrt}/F_w$ has sign $(-1)^{H(t)+H(2t)}$. In the inherited case $q\nmid F_w$ and
$$
 F_{wrqt}\equiv (5/q)F_{wrt}\pmod q
$$
by Frobenius in the Binet formula, where $(5/q)$ is the Legendre symbol. Since $q\equiv1\bmod4$ the extra sign has trivial character modulo $q$. At $qt$ the test is positive by (7), so the original sign is positive as well. Thus (3) follows on all positions prime to 3 using odd lifts. This last contradiction proves the proposed theorem.

**Scope.** The same proof of nonsquareness alone works for every positive odd starting coefficient. Use $V_w(B)$ in Part VI, keep only the ordinary square branch, and omit the rank calculation. The odd-multiplicity result above is stated only for ordinary Fibonacci numbers.
