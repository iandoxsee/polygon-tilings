# Sparse angular intervals throughout the nonreal range

[Earlier local computation](geometry30.md) · [Lean packing argument](PackingGeo31.lean)

**Paper theorem.** For every sufficiently large $n$ there is a computable union $E_n$ of at most $n^{2/3+o(1)}$ intervals in $(0,1/2)$ of total length at most $n^{-1/3+o(1)}$ such that **every admissible nonreal Lucas pair** with
$$
 x=\pi^{-1}\arccos(|P|/(2\sqrt Q))\notin E_n
$$
has an odd-multiplicity primitive prime at $n$. This covers the whole interval of angles, including fixed interior subintervals, all coefficient residues including $Q\equiv2\bmod4$, and every correction. The union is chosen before $P,Q$.

For $1\le |P|\le2H$, $1\le Q\le H^2$, the fraction of admissible nonreal pairs failing at $n$ is
$$
 \ll n^{o(1)}\min\{n^{-1/3}(1+n/H^2),\ n^{-1/6}+n^{2/3}/H^3\}.
$$
It goes to zero uniformly for $H\ge n^{2/9+\delta}$ at any fixed $\delta>0$. These are bounds for a single index at a time. They do not establish exclusion for every fixed pair, or emptiness of the exceptional intervals.

## An explicit list of possible cuts

Use the [notation and reciprocity argument](geometry30.md). For $0<a<n/2$ with $(a,n)=1$ call $a$ a label. A cut is the interval between consecutive $a/n$, allowing also the endpoints 0 and $1/2$. Admissibility excludes equality to a label. The negative embeddings of $B=P^2-Qs$ are precisely the labels with $a/n<x$, where $s=2+\zeta+\zeta^{-1}$ at a primitive $n$th root $\zeta$. Write
$$
 \sigma_r(a)=\operatorname{sign}\sin(\pi r a/n),\qquad
 U(r)=\zeta^{(1-r)/2}(1-\zeta^r)/(1-\zeta).
$$
Throughout take $r\equiv1\bmod24$ coprime to $n$. This makes $U(r)$ a unit with signs $\sigma_r(a)$.

Compute the possible corrections $t=1$ and $t=\ell$ for a prime $\ell\mid n$ with $M=n/\ell^{v_\ell(n)}$ dividing $\ell-1$ or $\ell+1$. There is at most one such prime for $n>30$ by the [order argument](geometry30.md#local-signs). Set $M=1$ for $t=1$. Always $M\le\sqrt n+1$ since $M\le\ell+1$ and $\ell M\le n$ when $t>1$.

For each coefficient row in [Geometry 30](geometry30.md), use its reference factor $B_0$. Separate the two choices of $\epsilon$ when $P$ is even. Include the missing row $Q\equiv2\bmod4$ by taking $B_0=1+2s$. Let $J(r)=1$ except in this last row, where it equals the [explicit Jacobi symbol](geometry30.md#the-missing-dyadic-row-has-an-explicit-sign) $J_n(r)$. The condition for retaining a cut is
$$
 \prod_{a/n<x}\sigma_r(a)=
 \left(\prod_{B_0(a)<0}\sigma_r(a)\right)J(r)L(r)
 \qquad\text{for every permitted }r.                              \tag{1}
$$
Here $B_0(a)$ means the real embedding at $a$. For $t=1,2$ take $L=1$. For $t=\ell$ odd prime and $M=1$ use $L(r)=(r/\ell)$. Otherwise for $t=\ell$ odd prime choose **one** element $\lambda$ of order $M$ in $\mathbb F_{\ell^2}^\times$ with rational trace. Use it for every $r$, with
$$
 L(r)=\chi_\ell\!\left(\lambda^{(1-r)/2}(1-\lambda^r)/(1-\lambda)\right),
$$
where $\chi_\ell$ is the quadratic character of $\mathbb F_\ell$. Take the union over all choices. This is a finite test since all functions are periodic modulo $24n$. Periodicity of $J_n$ follows also by evaluating the Laurent polynomial $U(r)$ at the finitely many prime ideals of $1+2s$. For $t=2$ one may discard rows in which $B$ cannot vanish at two. The program conservatively keeps them.

Necessity of (1) follows by pairing $B/B_0$ with $U(r)$ by Hilbert reciprocity, exactly as in [the preceding argument](geometry30.md#local-signs). In particular the dyadic place at $t=2$ has $v(B/B_0-1)\ge2e-1$ and $v(U(r)-1)\ge2$, with $e=v(2)$. The derivative check there uses $r\equiv1\bmod24$. At any odd zero of the references other than $1+2s$, the root reduces to order dividing $2,3$ or $6$. Thus $U(r)$ reduces to one, including at a reduction to one since then this reference zero has residue characteristic three. The row $1+2s$ contributes its Jacobi symbol irrespective of sharing a prime with the correction.

For **two retained cuts of the same row and $t$**, the product of $\sigma_r$ on the intervening label block equals $L_1(r)L_2(r)$. It is one for $r\equiv1\bmod24M$, and it is unchanged upon adding a multiple of $24M$ to $r$ whenever both multipliers are permitted. Indeed if $M>1$ each local value depends only on $r\bmod 2M$. For $M=1$ the two correction functions coincide. This does not require the unknown trace at a returning prime to be the same. In particular, there is no factor counting the possible $\lambda$ in the angular bound.

## Two elementary tools

Write $G=16^{\omega(n)}+1=n^{o(1)}$. In any $G$ consecutive integers we can avoid at most two prescribed residues at each prime $p\mid n$, $p\ge5$. Inclusion-exclusion gives main term at least $G/3^{\omega(n)}$ and error at most $3^{\omega(n)}$. With one forbidden residue we can include 2 and 3 too. Thus consecutive labels differ by at most $G$, and every cut has length at most $G/n$, including the two end cuts for large $n$.

Here is a precise two-dimensional approximation lemma. Use $B'$ equal to $24$ or $24M$, put $g=(B'/2,n)$ and $K=n/g$. A multiplier $r=1+B't$ gives the two phases modulo one
$$
 (r/(2n),ra/(2n))=(1/(2n),a/(2n))+(u,v)/K,\qquad
 u\equiv (B'/2g)t\bmod K,\quad v\equiv au\bmod K.
$$
Here $B'/2g$ denotes $B'/(2g)$. The lattice $\Lambda_a$ of integer pairs with $v\equiv au\bmod K$ has determinant $K$. Say a label is exceptional for this lattice if it has a nonzero vector of Euclidean length at most $S=10000DG$, for a positive integer $D$ with $S<K$. There are at most
$$
 3S^2 n/K                                                        \tag{2}
$$
exceptional labels. Indeed no short vector has $u=0$. Change its sign to make $1\le u\le S$. For each $u$ the possible $v$ are multiples of $d=(u,K)$ in $[-S,S]$, at most $3S/d$. Each gives at most $d$ residues $a\bmod K$.

At any other label one can hit any open square of side $1/(200D)$ in the two phases, with $r$ coprime to $n$. One may simultaneously require $r+\Delta$ coprime to $n$ for any fixed multiple $\Delta$ of $B'$. To see this, complete a shortest vector of length $s_0$ to a basis and subtract a multiple of it from the other vector to make its projection of length at most $s_0/2$. The perpendicular component has length $K/s_0$, so shortestness gives $s_0^2\le2K/\sqrt3$. Both lengths are at most $2K/s_0$. Express the desired center, translated and scaled by $K$, in this basis. Each coordinate can vary among $G$ consecutive integers within distance $G$ of its real target. The resulting phase error is at most $4G/s_0<1/(400D)$.

For coprimality, the two basis first coordinates have gcd one because the lattice projects onto $\mathbb Z$. At any $p\mid n$ not dividing $B'$, one has $p\mid K$ and $t$ is an invertible multiple of $u$ modulo $p$. First choose the first basis coefficient avoiding both forbidden residues at primes dividing the second basis vector's first coordinate. Then choose the second coefficient avoiding the remaining primes. All relevant primes are at least five. At primes dividing $B'$ both numbers are already units. Add an arbitrarily large multiple of $K$ to $t$ for positivity if necessary.

## First proof with the correction modulus

Use $B'=24M$. Then $K\ge n/(12M)\gg\sqrt n$. Choose $D=\lfloor K^{1/3}/(10000G)\rfloor$. Represent every cut except the last by its first unpassed label $a$. Suppose that two retained cuts begin at $a<b$ with $b-a\le D$ and $a$ is not exceptional. With $d=1/(100D)$ choose the phases of $r$ at $a$ in
$$
 10d<X<11d,\qquad -3d/4<Y<-d/4.
$$
The lemma gives this choice. The first label has negative sine and every subsequent integer through $a+D$ has positive sine, since $0<Y+jX<1/2$ for $1\le j\le D$. This contradicts (1). Thus all nonexceptional retained starts are spaced more than $D$ apart. By (2) the count including the last cut is at most
$$
 2+n/D+3S^2 n/K\ll n K^{-1/3+o(1)}.
$$
This already gives total length at most $n^{-1/6+o(1)}$, and $n^{-1/3+o(1)}$ when $M$ is bounded. [PackingGeo31.lean](PackingGeo31.lean) checks the isolation of the first label by modular inequalities and the packing count assuming separator supply and the even sign rule.

## Improving the exponent with two multipliers

Use $K_1=n/(12M,n)$ for a **difference** and $K_0=n/(12,n)$ for the **initial multiplier**. Set
$$
 D=\left\lfloor \frac{n^{1/3}}{10000G}\right\rfloor,\qquad
 d=1/(100D).
$$
For sufficiently large $n$ this is positive and $K_1\ge4/d$ since $K_1\gg\sqrt n$. Discard starts exceptional in the lemma with $B'=24$, $K=K_0$. This costs at most $3S^2n/K_0$ starts.

Suppose two remaining cuts start at $a<b$ with $b-a\le D$. Among the five points $ja/K_1$ modulo one, $0\le j\le4$, two are at circular distance at most $1/5$ by the sum of successive gaps. They are distinct since $a$ is a unit. Hence for a signed integer $u$ with $1\le |u|\le4$ there is a real lift $y_0$ of $au/K_1$ satisfying
$$
 1/K_1\le y_0\le1/5.
$$
Put $k=\lceil d/y_0\rceil$. Then $y=ky_0\in[d,1/5]$, since when $k>1$ we have $y<2d$. Also $x'=ku/K_1$ satisfies $|x'|\le4d+4/K_1\le5d$. The pair $(x',y)$ modulo one is the phase pair at $a$ of a multiple $\Delta$ of $24M$, by the definition of $K_1$.

Apply the approximation lemma at $a$ with $B'=24$ and $K=K_0$ to choose $r$ in the same phase rectangle $(X,Y)$ as in the first proof. Keep both $r$ and $r+\Delta$ permitted. At $r$ the product of signs on the block is negative. At $r+\Delta$ every integer from $a$ through $a+D$ has positive sine. Indeed
$$
 0<Y+y+j(X+x')<1/5+16dD<1/2\qquad(0\le j\le D).
$$
This contradicts periodicity of the block product after (1). Thus the retained starts outside the exceptional set are spaced more than $D$ apart. [PackingGeo31.lean](PackingGeo31.lean) checks this second packing argument as well, assuming supply of pairs with the two modular inequalities and equality of the two block parities. The count is $O(n/D+S^2n/K_0)=n^{2/3+o(1)}$. There are boundedly many coefficient rows and possible $t$, and the argument compared the whole union over possible returning traces inside each row.

## Counting coefficient pairs

For fixed $P>0$, $Q=P^2/(4\cos^2(\pi x))$ increases on $(0,1/2)$. Counting integers in these image intervals costs at most one extra per interval per $P$. For the lengths, at a given angle sum the derivative over $P\le2H\cos(\pi x)$. It is
$$
 \ll \cos^{-3}(\pi x)\sum_{1\le P\le2H\cos(\pi x)} P^2\ll H^3.
$$
Thus $N$ intervals of total length $w$ account for $O(H^3w+HN)$ pairs, also allowing negative $P$. There are $\gg H^3$ admissible nonreal pairs by ordinary coprime density in a rectangle, removing the degenerate equations from [the admissibility criterion](Admissible27.lean). This gives the finite box estimate.

## Lowering the height requirement by counting collisions

Normalize to $P>0$. Let $N$ be the number of retained cuts in the union over rows, let $m_i$ be the number of normalized pairs in cut $i$ and write $M_*=\sum m_i$. We will bound the number of ordered distinct pairs in common cuts without charging a rounding cost at every value of $P$.

Two distinct normalized pairs in the same cut with $R=\max(P_1,P_2)$ satisfy
$$
 0<|P_1^2 Q_2-P_2^2 Q_1|\le Z_R=4\pi H^3 R G/n .
$$
Indeed $P/\sqrt Q=2\cos(\pi x)$ has derivative of absolute value at most $2\pi$. Factor the difference of squares and use $Q_1Q_2(P_1/\sqrt{Q_1}+P_2/\sqrt{Q_2})\le2RH^3$ and the cut length $G/n$. Coprimality and normalization rule out zero.

Fix $P_1,P_2$ and put $h=\gcd(P_1,P_2)$. There are at most $2Z_R/h^2$ nonzero signed determinant values since they are multiples of $h^2$. For each value the possible $(Q_1,Q_2)$ lie in one translate of the lattice generated by $(P_1^2,P_2^2)/h^2$. The coordinate with larger step permits at most $1+H^2h^2/R^2\le 5H^2h^2/R^2$ possibilities since $R\le2H$. There are at most $2R$ choices of the first coefficients for each $R$. Hence
$$
 \sum_i m_i(m_i-1)\le \sum_{R\le2H} 20 Z_R H^2/R\le160\pi H^6G/n.
$$

By Cauchy and [Count31.lean](Count31.lean), a bound $D_*$ on the sum gives $M_*^2\le N(M_*+D_*)$, and thus $M_*\le N+\sqrt{ND_*}$. With $N\le n^{2/3+o(1)}$ and $D_*\le H^6 n^{-1+o(1)}$ for every height, division by the box count gives the second bound in the theorem. This improves the threshold even if an individual cut contains very few points. The common-cut hypothesis is essential, and the argument allows singletons to survive.

## Reproducing the angular test

Run `python3 geometry31.py 679 903` with SymPy. The [program](geometry31.py) constructs (1) using the recurrence $T_{i+1}=xT_i-T_{i-1}$ for the powers of a trace $x=\lambda+\lambda^{-1}$. The multiplier progression needs only $n/(12,n)$ steps because each sign depends on $r\bmod 2n$. For the two stress tests the program retains four cuts each, out of 289 and 253 respectively. The fractions of $(0,1/2)$ covered are $1/97$ and $13/903$. These fractions measure angles, not the fraction of coefficient pairs, and the tests leave surviving intervals. The program is unnecessary for the asymptotic proof.

An independent check of the local signs before assuming failure is available in [audit-geo31.py](audit-geo31.py). In (1) replace $L(r)$ by the Jacobi symbol of $U(r)$ evaluated at trace $P^2/Q-2$ modulo the odd part of $|A|$. This includes every primitive prime with its actual exponent. Use the original recurrence and previous maximal divisor terms to compute $|A|$. Running `python3 -B audit-geo31.py` verified 67,800 sign identities at $31\le n\le80$, including 428 with $t=2$ and 1,959 with an odd correction. The check uses numerical angles kept away from label boundaries and is not part of the proof.
