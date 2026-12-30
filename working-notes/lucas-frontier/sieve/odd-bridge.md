# Odd-degree descent for a class obstruction

**Proof draft.** In the [two-orbit proof](orbits.md#3-linking-the-orbits-at-277-and-349), one needs to compare the square classes on two different orbits of trace indices. At 277 and 349 the original calculation used sextic class groups and five auxiliary primes in total. The argument below uses two cubic fields, one auxiliary prime per conductor and explicit norm certificates. It proves the equality of square classes needed on the two orbits. It does not assert that the common class is rational, which would be needed in the older one-orbit supplement but is unnecessary for [the second tangent](curvature.md).

## 1. Odd orbits force constant signs

For a prime $p\ge7$ put $d=(p-1)/2$ and identify $G=(\mathbb Z/p)^\times/\{\pm1\}$ with $1,\dots,d$ by folding opposite residues. No nonempty proper integer interval in this list is invariant under a nonidentity multiplier of odd order.

Indeed, write the interval as $a<j\le b$ and the multiplier as $u$. The sums of $j^2$ and $j^4$ over it must vanish modulo $p$, since $u^2,u^4\ne1$ and folding preserves even powers. Thus the prefix sums
$$
 S_2(n)=n(n+1)(2n+1)/6,\qquad
 S_4(n)=S_2(n)(3n^2+3n-1)/5
$$
take the same values at $a,b$. If $S_2$ is nonzero, division gives $(b-a)(a+b+1)=0\bmod p$, impossible since $0<b-a\le d$ and $a+b+1\le2d$. Otherwise $a=0,b=d$, as claimed.

In $K=\mathbb Q(\zeta_p)^+$ let $\eta_i=\zeta_p^i+\zeta_p^{-i}$ and
$$
 V_i=\frac{sQ(z-\eta_i)}{1+c\eta_i},\qquad c\in\{0,1,-1\}
$$
with the same rational $z$, sign $s$ and twists as in [§2 of the two-orbit proof](orbits.md#2-constructing-the-cover). Suppose $V_1/V_\tau$ is square for an odd-order multiplier $\tau\ne1$. The negative signs of $V_1$ are invariant under $\tau$. Since the traces decrease in folded order, this sign set is an interval or its complement. Therefore the signs are constant. In particular **every** ratio $V_i/V_j$ is totally positive, including between distinct orbits. No condition on unit signatures is required for this step.

## 2. A reduction to the odd part of the degree

Write $k=K^{\langle\tau\rangle}$, and let $F$ be the maximal odd-degree subfield of $k$. Let $L$ be a finite set of rational primes splitting completely in $K$.

**Lemma.** Suppose the ideal classes of all primes above $L$ generate $\mathrm{Cl}(F)/2\mathrm{Cl}(F)$ for the ordinary ideal class group. Any quadratic extension of $k$ unramified everywhere (including the real places), split at all places above $L$, is trivial.

**Proof.** If the associated group of square classes is nontrivial, the cyclic 2-group $H=\operatorname{Gal}(k/F)$ fixes a nonzero class. Indeed its action on the nonzero elements of the span of the translates of one such class has odd cardinality and hence a fixed point. Write $E/k$ for the corresponding quadratic extension. It is Galois over $F$. Its group over $F$ is abelian since the kernel is central of order two and the quotient is cyclic.

Only $p$ ramifies in $k/F$, and it is totally ramified there. Thus inertia at $p$ in $E/F$ projects isomorphically onto $H$ because $E/k$ is unramified. Its fixed field is a quadratic extension of $F$ unramified also at $p$. It is totally real, unramified at all other finite places and split at every place over $L$. By the Hilbert class field correspondence this yields a nonzero character of $\mathrm{Cl}(F)/2\mathrm{Cl}(F)$ vanishing on the indicated generators, impossible. This includes $H=1$.

To apply the lemma, put $W=V_1/V_b$ for any multiplier $b$. Its class is $\tau$-fixed by the square ratio in §1, since $G$ is abelian. It is represented by $w=N_{K/k}W$ since the norm has odd degree. As in the two-orbit proof, the ratios have even valuations at all finite primes, including the unique prime over $p$, and zero dyadic digit. By §1 they are totally positive. It follows that $w$ is totally positive with even valuations and square modulo four at every place above two, so $k(\sqrt w)/k$ is unramified everywhere. To finish it suffices to force local squares at the places above $L$.

A general consequence is that if $[k:\mathbb Q]$ is a power of two, then no auxiliary primes are needed for this comparison. One can take $F=\mathbb Q$ and $L$ empty. This argument does not prove the starting orbit ratio, which remains a separate input.

## 3. The two cubic certificates

For $(p,\tau)=(277,113),(349,64)$ we have $[k:\mathbb Q]=6$ and $[F:\mathbb Q]=3$. Use the single auxiliary prime $l=1109,3491$ respectively, both one modulo $p$. Reduce the traces at a primitive $p$th root modulo $l$. Within each $\tau$-orbit the quadratic characters of $(z-\eta_i)/(1+c\eta_i)$ must be constant where nonzero, taking the numerator to be one at infinity. The [enumeration](odd_bridge.py) over $\mathbb P^1(\mathbb F_l)$ leaves only $\pm2,\infty$ for $c=0$ and $-c$ otherwise. At these possibilities no numerator or denominator vanishes and all orbits have the same character. This holds at every place since changing the primitive root permutes the orbits. Thus $W$, and hence $w$, is locally square at all those places.

For the ideal classes, the discriminant of $F$ is $p^2$ by the conductor-discriminant formula. The Minkowski bound is $2p/9$. Inert primes give principal ideals and $p$ exceeds the bound. The splitting criterion for a prime $u\ne p$ is $u^{(p-1)/3}=1\bmod p$. Here are all split primes up to the bound.

| $p$ | $l$ | Small split primes $u$ |
|---:|---:|---|
|277|1109|2, 13, 19, 37, 41, 59, 61|
|349|3491|11, 17, 31, 37, 41, 47, 53, 61, 67|

For each $u$ the script supplies an algebraic integer with absolute norm $u$ or $ul$. Thus some prime above $u$ is principal or is equivalent to the inverse of a prime over $l$. Conjugation takes care of all primes above $u$. Consequently the primes above $l$ generate even the full class group of $F$.

For example, at 277 let $x=\sum_{a^{92}=1\bmod277}\zeta_{277}^a$. The element $(-x^2+21x-62)/4$ has norm $2218=2\cdot1109$. In general the period $x$ is the sum over the subgroup of order $(p-1)/3$, hence belongs to $F$ and has degree three by linear independence of the nonconstant powers of $\zeta_p$. The respective period polynomials are
$$
 X^3+X^2-92X+236,\qquad X^3+X^2-116X-517.
$$
The script verifies them by cyclic convolution and checks each certificate by the characteristic polynomial of multiplication in the power basis. Integral coefficients of that monic polynomial certify integrality without an integral basis. The norm is the determinant.

Run `python3 odd_bridge.py` with Python 3.10 or later. The [output](odd-bridge.txt) records the norms and finite-field tests, with $l$ coding infinity in the hit lists. PARI/GP helped find the certificates. The verifier uses only Python's standard library. This replaces the original sextic comparison for the two-orbit curves, conditional on their starting square ratios. It does not handle arbitrary class-group components or certify the geometric descent. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, search and checks.

## 4. Detecting signs even without an orbit of squares

The sign argument extends to **any nontrivial multiplier** at $p\ge79$ for the intervals arising in §1. This needs invariance of the sign set alone. It does not presume square ratios.

If the multiplier has order greater than two modulo sign, the same $S_2,S_4$ proof applies. Otherwise take $u^2=-1\bmod p$. A proper prefix is never invariant since $S_2$ vanishes only at $0,d$. The interval between two distinct cutoffs in the twisted cases has an endpoint $n=\lfloor p/3\rfloor$ or $\lfloor p/6\rfloor$. Write $t_n=n(n+1)$. On an invariant interval the sums of second and sixth powers vanish. Therefore $S_2(a)=S_2(b)\ne0$, and
$$
 \frac{S_6(n)}{S_2(n)}=\frac{3t_n^2-3t_n+1}{7},\qquad
 S_2(n)^2=\frac{t_n^2(4t_n+1)}{36}
$$
take equal values at both endpoints. Since $t_a\ne t_b$, the first equality gives $t_a+t_b=1$ and the second then gives $t_a t_b=5/4$. Each endpoint must satisfy $4t_n^2-4t_n+5=0$. But the prescribed endpoint gives $t_n=-2/9$ or $-5/36$ modulo $p$. The two values of the quadratic are $17\cdot29/81$ and $25\cdot73/324$. This proves the assertion. The endpoint condition matters. For example at 17 the interval $\{6,7\}$ is invariant under multiplication by four modulo sign.

Here is a sufficient rank test **for signs only**. Suppose $p\ge79$, the ratios $V_i/V_j$ have even valuations and zero dyadic digits, and $d=2^a m$ with $a\ge1$ and $m$ odd. Let $k$ be the codimension in $\mathbb F_2^G$ of the span of the signatures of the conjugates of a sine unit for an odd primitive root. If $m=1$ or
$$
 k\le 2^{a-1}\min_{r\mid m,\ r\text{ prime}}\operatorname{ord}_r(2),
$$
then the signs of $V_1$ are constant.

Indeed, let $T$ be a generator of $G$ acting on vectors by cyclic translation. Put $M$ equal to the orthogonal complement of those signatures. For the sign vector $v$ of $V_1$, Hilbert reciprocity applied to the ratio and the units gives $(T-1)v\in M$. The odd finite symbols vanish by even valuations and the dyadic symbols by local unramifiedness. The signature of the generating unit has odd weight by Gauss's lemma. Thus $M$ has no $T-1$ primary part. In detail, any nonzero such component would contain a nonzero fixed vector, necessarily the constant one vector, contradicting odd weight. Also $(T-1)v$ has no $T-1$ primary part, so this part of $v$ is fixed, while all other parts belong to $M$ by invertibility of $T-1$ there.

The remaining irreducible factors of $X^m-1$ over $\mathbb F_2$ have degree at least the displayed minimum by Frobenius orbits. A primary component of $M$ of dimension at most $k$ therefore has exponent at most $2^{a-1}$ in its minimal polynomial. This follows by taking a vector of maximal primary exponent and counting the dimension of its cyclic span. Hence $T^{d/2}-1=(T^m-1)^{2^{a-1}}$ kills $M$. When $m=1$ there is no remaining component. Thus the sign vector is invariant under the involution and the interval argument applies. This conclusion leaves the odd class-group obstruction for ratios separate.

### A stronger threshold, including odd degrees

For $p\ge79$, $d=2^a m$, $m>1$ odd and **any** $a\ge0$, define
$$
 C(d)=\min_{\mathcal D}\left(
 \sum_{e\in\mathcal D}\operatorname{ord}_e(2)
 +B_a\min_{e\in\mathcal D}\operatorname{ord}_e(2)\right),
 \qquad B_0=0,\quad B_a=2^{a-1}\ (a\ge1).
$$
Here $\mathcal D$ ranges over sets of divisors $e>1$ of $m$ with least common multiple $m$. Then $k<C(d)$ forces constant signs under the same valuation and digit assumptions.

Indeed, a nonconstant sign vector must have exact period $d$ by the interval argument. Its nonconstant primary components lie in $M$ as above. The odd part of its period is the least common multiple of the orders $e$ of the irreducible factors appearing there. Each distinct order costs at least $\operatorname{ord}_e(2)$ dimensions. For even $d$, at least one factor must occur to exponent strictly above $2^{a-1}$ in the vector's minimal polynomial. Otherwise $T^{d/2}$ would fix the vector. This costs at least the extra term displayed. Counting the independent primary components of the cyclic span gives $k\ge C(d)$, as required. For example, when $m$ is an odd prime the threshold is $(1+B_a)\operatorname{ord}_m(2)$.

This is an obstruction to nonconstant signs for the indicated intervals. It does not claim that every binary vector reaching the dimension threshold is the sign vector of an arithmetic candidate.

For orientation, [a finite comparison](sign_threshold.py) with Python 3.10+ and SymPy gives 555 full signature ranks among the 648 primes from 79 through 4999. The dimension threshold covers 646, and the other two pass a direct period check. Indeed if $w(X)$ encodes the primitive sine signature in cyclic order, the shift polynomial $\gcd(w,X^d-1)$, up to reversing the shift, annihilates its orthogonal complement $M$. This follows from the vanishing cyclic correlations and Bézout's identity. The degree of the gcd is $k$. At 311 and 3067 the gcd divides $X^{31}-1$ and $X^{511}-1$ respectively, giving proper periods in both cases. Thus the sign conclusion applies across this finite range. A full period is possible in other settings, and the threshold is only sufficient.
