# A single family passes the six size tests together

[Research audit](reset35.md) · [Earlier local example](../sieve/local-limits.md) · [Two signs](pade-split.md) · [Four signs](four32.md) · [Six displacements](free34.md) · [Lean](Balance35.lean) · [Independent check](balance35.py)

## What this rules out

Choose any finite set of indices $n>30$, any finite set of rational test primes with prescribed precision, and any positive integer $k$. There are arbitrarily large coprime integer Lucas pairs $(P,Q)$ with $Q=q^2>0$, $P>2q$, with the following properties **on the same pair**. The pair depends on the finite requirements.

1. At every prescribed prime the coefficients can agree with $(1,0)$ to that precision. At the primes above them every individual factor $P^2-s_iQ$ is locally square and all the factors are positive at infinity. Here $s_i=2+\zeta_n^i+\zeta_n^{-i}$ for primitive labels modulo inversion. We can include every index prime, so the index correction is one. Any prescribed finite menu of [fixed Jacobi probes](probe33.md) can be forced to give $+1$ by including its moduli.
2. Each of the six numbers
$$
 Q,\quad P^2,\quad P^2-Q,\quad P^2-2Q,\quad P^2-3Q,\quad P^2-4Q
$$
has at least $k$ distinct prime divisors and splits into **coprime factors both of size $\asymp P$**. Each number is itself $\asymp P^2$. Also $q$ is a product of four coprime integers each $\asymp P^{1/4}$. In particular the necessary size inequalities in the two- and four-sign tests, for any fixed finite choices of their precision parameters where applicable, hold eventually. Removing the bounded dyadic factors in those tests does not change the asymptotics.
3. Every chosen index has an outside primitive prime of valuation **one**. We can prescribe separate such primes for the different indices. Thus none of these examples is a Lucas counterexample.
4. Even one common integer per index can match prescribed local square-root signs simultaneously across all applicable rows, at growing modulus, while approximating the true positive square root at infinity. The exact precision range is given below.

The first statement by itself has precedents. The important point is its compatibility with the balanced factorizations and a common approximate integer. This addresses size, cardinality and congruences. It does not assert that all Galois, ideal, Jacobian or higher sign-pattern conditions are met.

## A rational substitution

Set
$$
 P=X^2-16Y^2,\qquad q=Y(29X+270Y).
$$
The two less immediate factorizations are
$$
\begin{aligned}
 P^2-2q^2&=((X-18Y)^2-968Y^2)((X+18Y)^2-98Y^2),\\
 P^2-3q^2&=((X-10Y)^2-2352Y^2)((X+10Y)^2-3Y^2).
\end{aligned}
$$
One way to find them is to make the discriminant $64+1080z+841z^2$ of $X^2-16=z(29X+270)$ square at both $z=\sqrt2,\sqrt3$. Its values there are $(36+15\sqrt2)^2$ and $(20+27\sqrt3)^2$. The rows at 1 and 4 factor by differences of squares and $P^2$ by squaring $X\pm4Y$.

Use $Y=29u,\ X=v-270u$. Then $q=29^2uv$. For the $Q$ row use $(29^2u)^2$ and $v^2$. This places both copies of 29 on one side of $q$ and avoids a spurious common divisor. All displayed factors have the asserted sizes when $90<X/Y<100$ and $Y>0$. This also gives $P>2q$. [Balance35.lean](Balance35.lean) verifies the identities, the real inequality and the critical-value calculation.

## Congruences

All constructions here are homogeneous in $u,v$. At each prime imposed below we specify only a projective ratio, realized with $\gcd(u,v)=1$.

For $P,q$ and for the two factors in each row choose the finite set of bad primes dividing the relevant pairwise homogeneous resultants, together with $2,3,29$. These resultants are nonzero. The map
$$
                     z(T)=(T^2-16)/(29T+270)
$$
has coprime numerator and denominator. The fibers at $0,\pm1,\pm2,\pm\sqrt2,\pm\sqrt3$ are simple by the displayed discriminant. In particular the factors in each row are disjoint in the projective line. At each bad or prescribed prime impose $u=0,v=1$ to the required precision, at least modulo eight at two. This makes $P=1,q=0$ there. In the $Q$ row the first factor may vanish but the second is a unit. It follows outside and inside this set that the two factors in each row are coprime, and $\gcd(P,q)=1$. The local square assertions follow by Hensel's lemma.

For the prime counts, include as many fresh primes in $u$ as desired. For each other row take $k$ additional distinct good primes with a root of the row in $T=X/Y$. These exist by Schur's theorem on prime divisors of values of a nonconstant integral polynomial. Use $u=1,v=29T+270$ at each such prime. Avoid primes from all previous steps.

For each chosen $n$ set $d=\varphi(n)/2$ and $F_n(A,B)=\prod_i(A-s_i B)$. The polynomial
$$
                 F_n((T^2-16)^2,(29T+270)^2)
$$
is nonconstant and separable over the rationals. Indeed a repeated root would give a critical value $z$ with $z^2=s_i$, so $(841s_i+64)^2-1080^2s_i=0$, impossible since $s_i$ has degree $d\ge6$. It has no common root with the six rows, since $s_i$ is not a rational center. Use Schur again, avoiding the finite bad set, $2n$, the discriminant of this polynomial and all the rows' resultants with it. At a fresh root prime $\ell_n$ take a lift different from the unique root modulo $\ell_n^2$, and impose $u=1,v=29T+270$ at that precision. Homogeneity transfers the simple valuation to $F_n(P^2,Q)$. The [exact layer criterion](audit27.md) makes this a primitive prime of valuation one.

## Four coprime blocks while preserving every congruence

Let $L$ be the combined modulus. Choose positive representatives $u_0,v_0$ with $\gcd(u_0,v_0)=1$, $u_0>1$, $v_0>80u_0$. This follows by fixing $u_0$ first, then using CRT to avoid the remaining prime divisors of $u_0$ in $v_0$. Put
$$
 (a,b,c,e)=(t+u_0,2t+1,80t+v_0,76t+1),\qquad u=ab,\quad v=ce .
$$
Take $t$ through positive multiples of $L$ and every absolute pairwise determinant of these four affine forms. All determinants are nonzero by the chosen inequalities. A common prime divisor of two values divides their determinant, hence divides $t$ and would divide both constant terms, which is impossible. The prime 29 divides $u_0$ and misses $b,c,e$. Thus $29^2a,b,c,e$ give the four blocks. Finally $v/u\to3040$ and $X/Y\to2770/29\in(90,100)$. Each block is of order $t$ and $P$ is of order $t^4$.

## Why improving the constants does not fix the size test

For a rational argument $z=A/B$ in lowest terms, let $H=\log_2\max(|A|,|B|)$. The earlier [Lean height inequality](../sieve/gap-theorem.md) uses the least discrepancy $\eta$ between one half and the fraction of negative local log weight assigned to a subset of places. Use $(A,B)=(Q,P^2)$ or $(P^2-jQ,Q)$ for any of the five other rows. The primes of just one of the coprime factors of $A$ carry $\log_2 P+O(1)$, while $H=2\log_2 P+O(1)$. Consequently
$$
                 \eta=O(1/H),\qquad H\eta^2\longrightarrow0 .
$$
No reduction of a **fixed positive right side** of that inequality can force a contradiction on these inputs. The same calculation works with the four quarter weights at $q/P$. A theorem about which assignments can arise from an exact root could still succeed.

## How much can one common integer imitate?

Write $F=F_n(P^2,Q)>0$, so $F\asymp_n P^{2d}$. Use the $Q$ row and any finite centers $j$ with $F_n(j,1)=1$. This includes all six rows when $n$ has at least three distinct odd prime divisors by [the unit argument](free34.md). The six moduli are pairwise coprime since a common prime of two finite rows divides their index difference, and $6\mid q$.

At each applicable row with modulus $A_i$ assign opposite signs to its two factors. At $Q$ put plus on the first. At odd primes dividing these factors take the roots $\pm P^d$ at $Q$ and $\pm q^d$ at the other centers. Each lifts to every precision at odd primes by Hensel. At two the initial congruence with $P^d$ can lose one binary digit. Choose the analytic plus root since $Q\equiv0\bmod8$ and $P\equiv1\bmod8$. This root of $F$ agrees with $1$ to any required fixed precision by starting with high enough precision on $u,v$. For chosen positive exponents $h_i$ put $h=\sum h_i$ and $M=\prod A_i^{h_i}$. By CRT a single residue class modulo $M$ realizes all these signs and powers. Take its representative $m$ immediately below or equal to $\lfloor\sqrt F\rfloor$. If $2h<d$, then for all sufficiently large inputs
$$
     0<m<\sqrt F,\qquad m^2\equiv F\bmod M,\qquad
     0<1-m/\sqrt F=O_n(P^{2h-d}).
$$
Indeed $\sqrt F-m<M+1$ and $M\asymp P^{2h}$. Strict inequality follows from the outside witness. This includes a test at a growing modulus almost as large as $\sqrt F$ by assigning just the $Q$ row order $\lfloor(d-1)/2\rfloor$. It does not cover arbitrary orders.

For odd $n$ and even $d$, set $G_\pm(P,q)=\prod_i(P\pm q(\zeta_n^i+\zeta_n^{-i}))$. These are integral by Galois invariance. Their product is $F$ by permuting the labels by doubling. Each is positive of order $P^d$ and reduces to $P^d\bmod q$. The same calculation now supplies two integer approximations to the two square roots, modulo $q^j$ for any $1\le j<d/2$. Assign the four sign pairs $++$, $--$, $+-$, $-+$ respectively to $29^2a,b,c,e$. The signs of their product agree with the original two groups. These are two approximations tested together at $q$, separate from the preceding six-row approximation. No equality of their product with the latter representative is claimed.

At the opposite extreme, if $0\le F<M$ and $m^2<M$, then $m^2\equiv F\bmod M$ already means $m^2=F$. The useful content of such a test must lie in proving an independent exclusion of short representatives. Neither this equivalence nor the construction settles the intermediate range.

[The code](balance35.py) uses recurrence and lcm quotients, tests exact first occurrence and multiplicity separately, and checks CRT representatives by integer arithmetic. The existence proof, asymptotic estimates and applications of Schur and Hensel are outside Lean.
