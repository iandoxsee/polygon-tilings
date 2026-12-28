# From a single interval to unrestricted prime support

**Working reduction for independent review.** Arbitrarily high powers and arbitrarily many different primes enter at different stages. The [prime floor identities](prime-floor.md) discard repeated primes above three and a single factor of three. The remaining issue is to handle a product of any number of primes, with or without a higher power of three. Here a single elementary identity takes the [reciprocity condition](../reciprocity/signs.md) directly to the two global obstructions in the [Fibonacci draft](Fibonacci.md), abbreviated F. This eliminates the intervening Jacobi character evaluations, affine Dedekind sum conversions, and endpoint corrections from this route.

**Dependencies.** The interval identity below is independent of the drafts. The resulting unrestricted exclusion uses the projective identities, paths and modular arguments in F I and VII §§2–3 and the [background supplement](PS.pdf), abbreviated PS. The application to Lucas sequences also requires §§1–3 of the reciprocity draft. Those inputs remain under review. No finite test in this note verifies them.

## 1. The proposed exclusion

Let $m$ be odd and have at least two distinct prime factors, with $3\nmid m$ or $9\mid m$. Let $q$ be its largest prime and $d=m/q^{v_q(m)}$. Write
$$
 J_m(c)=\sum_{m/6<i<m/2,\ (i,m)=1}\left\lfloor ci/m\right\rfloor\pmod 2.
$$
Consider
$$
 J_m(cu)-J_m(c)=\epsilon[d\mid c]\chi_q(u) \tag{1}
$$
for all odd $c,u$ with $m\nmid c$, $(u,m)=1$. The additive Legendre bit $\chi_q$ is zero on squares and one on nonsquares. The bit $\epsilon$ is fixed, with $\epsilon=1$ allowed only when $d$ divides $q-1$ or $q+1$.

**Claim subject to the global inputs.** Equation (1) is impossible. There is no upper bound on $q$ or on the number of its smaller companions. The case $9\mid m$ will require only (1) at $3\nmid c$.

By [reduction of repeated primes](prime-floor.md), we may assume $m=3^b n$, where $b=0$ or $b\ge2$ and $n$ is squarefree and prime to six. This preserves the indicated restriction on $\epsilon$. In the case $b=0$ we have at least two primes in $n$, and in the case $b\ge2$ we have $n>1$. A single factor of three with at least two further primes reduces to $b=0$ by the same reference. For a single remaining prime above three see the prime tests in that note. For a power of three alone see the [projection note](projection.md).

## 2. An exact interval identity

Write $((x))=\{x\}-1/2$ off the integers, zero on the integers. Write $z_m(t)$ for the unique integer in $(-m/2,m/2)$ congruent to $t$ modulo $m$. Define
$$
 D_m(c,e)=m\sum_{i\bmod m}^{*} ((ci/m))((ei/m)),\qquad
 B_m(c,e)=\tfrac12(D_m(c,e)-D_m(c,2e)),
$$
where stars denote units. These are rational numbers. Congruence modulo two allows odd denominators.

Since $((x))-((2x))$ is minus the centered fractional part of $x$ when $x$ is not a half-integer, pairing opposite residues gives
$$
 B_m(c,e)=-\sum_{0<i<m/2,\ (i,m)=1}((ci/m))z_m(ei).
$$
In particular $z_m(3i)-3i=-m[i>m/6]$ in this sum. Therefore
$$
 B_m(c,3)-3B_m(c,1)=m\sum_{m/6<i<m/2,\ (i,m)=1}((ci/m)). \tag{2}
$$
For $m\nmid c$ no argument on the right is integral. At odd $c$ this gives $J_m(c)$ modulo two, up to the constant
$$
 K_m=\sum_{m/6<i<m/2,\ (i,m)=1}(i-m/2).
$$

In our cases $K_m$ is even. Without the unit restriction, the corresponding sum at odd level $r$ is $-2k^2$ for $r=6k\pm1$ and $-r^2/18$ for $3\mid r$, by the arithmetic progression formula. Inclusion and exclusion multiply each level-$r$ contribution by $(m/r)\mu(m/r)$. When $3\nmid m$ each is even. When $9\mid m$, pair $r=3^b e$ with $r/3$, $e\mid n$. The pair contributes $-\mu(n/e)mr/27$, an odd integer. The number of pairs is even because $n>1$. This proves
$$
 B_m(c,3)-3B_m(c,1)\equiv J_m(c)\pmod2. \tag{3}
$$

The two useful readings of (3) are immediate.

* For $3\nmid m$, unit scaling gives $B_m(c,3)=B_m(c/3,1)$, with division in the residue ring.
* For $9\mid m$, put $l=m/3$. If $3\nmid c$, then $B_m(c,3e)=3B_l(c,e)$. Indeed $z_m(3ei)=3z_l(ei)$. In the full sum over opposite pairs, each unit modulo $l$ has three unit lifts, and the three sawtooth values add to $((ci/l))$ by distribution.

In both cases the individual $B$ values at primitive pairs are integral at two by the projective calculation in F VII §2 or PS §4. The [finite identities companion](first-principles.md) gives a shorter derivation by counting odd residues. That integrality is needed only to separate the two summands in (3).

## 3. The two global inputs

Use $j_m=j_{T,m}$ in F VII §2 and PS §4. A pair is primitive if its two entries and the modulus have gcd one. The comparison of $j_m$ with $B_m$ modulo two is a correction depending only on prime divisibility. For squarefree $m$ it is unchanged by multiplying a coordinate by 3 when $3\nmid m$. For $9\mid m$ the corrections for $m$ and $m/3$ agree on pairs with both coordinates prime to three. Thus (3) gives the following equalities with no extra constant.

**When $9\mid m$.** Put $H(t)=j_m(t,1)+j_{m/3}(t,1)$. Then $H(c)=J_m(c)$ for every odd $c$ prime to three. Here $3\mid d$. Apply (1) with an odd lift of 2 to obtain $H(2t)=H(t)$ for every $t$ prime to three, including nonunits at the other primes. This is precisely the symmetry ruled out by F VII §3. This part does not use the local calculations in F VI or VII §4.

**When $3\nmid m$.** Write $j=j_m$ and put
$$
 h(x,y)=j(3x,y)+j(x,y),\qquad H(t)=h(t,3).
$$
Then $H(c)=J_m(c)$ at every odd lift of a nonzero residue. In particular $H(1)=0$. Also $H(0)=0$ by the axis identity.

For clarity, here are the finite steps before the global obstruction. Use the four-term identity, separate negation invariance, unit scaling and $j(y,x)=j(2x,y)$ from PS §4. Write $K(x,y)=j(x,y)+j(y,x)$. At $t\ne0,1,3\bmod m$, put $B=t-1$ and $C=t-3$. Adding the four-term identities at $(1,t),(3,t),(C,B),(C,3B)$ gives
$$
 K(1,t)+K(3,t)+K(C,B)+K(C,3B)=H(C)+h(B,t). \tag{4}
$$
All pairs are primitive, since $C-B=-2$ and 3 is a unit. This is the four-equation calculation in F V §3.

If $\epsilon=0$, (1) gives constancy of $H$ on every gcd class. By affine reduction in PS §4 the bit $h(x,y)$ then depends only on $(xy,m)$. Thus $K(3x,y)+K(x,y)=h(x,y)+h(2x,y)=0$, and likewise for the second coordinate. For any proper divisor $g$ of $m$ take $t=3\bmod g$ and $t=2\bmod (m/g)$. Then $(C,m)=g$ and both $B,t$ are units. Equation (4) gives $H(C)=0$. Hence $H$ vanishes everywhere, contradicting F I.

If $\epsilon=1$, (1) gives $H=0$ on units, and $H$ on the gcd class $d=m/q$ is balanced between zero and one. It also satisfies $H(2x)+H(x)=\chi_q(2)$ on that class. Here $q\ge11$, since $d$ has a prime at least 5 dividing $q\pm1$. Take $t=3\bmod d$ and let $t$ run through residues other than $0,1,3$ modulo $q$. Both $B,t$ are units and $(C,m)=d$. Hence $h(B,t)=0$, $K(1,t)+K(3,t)=0$, and
$$
 K(C,B)+K(C,3B)=h(C,3B)+h(2C,3B)=\chi_q(2).
$$
Consequently $H(C)=\chi_q(2)$ at $q-3$ of the $q-1$ positions. This contradicts balance. No modular-unit obstruction is needed in this branch.

## 4. Verification and limits

The [check](bridge.py) uses exact rational arithmetic to verify (2), (3) and the two scaling formulas through level 700. The [output](bridge.txt) covers 52,384 odd arguments. The principal independent review targets remain Hilbert reciprocity in the sign test, the path congruences and the modular bounded-denominator argument. The result is a simplification of the existing proposed classification, with no claim of priority or complete formal verification. The project used Astra 6.3 extensively, with ChatGPT and Codex assistance in mathematics, code and writing.
