# From independent exponents to one repeated prime

**Proof draft with a finite certificate.** Ian Doxsee used Astra 6.3 extensively for this research. This is a written combinatorial argument plus exact integer calculations. The [Lean endpoint proof](OddDescent.lean) verifies the combination of the two congruences in §1. The descent and certificate computation remain outside Lean. Its Lucas application uses the separate arithmetic and quarter-interval arguments in [the binary lift](quarter-bridge.md).

## Result

Take the odd-part separation test of [the binary lift](quarter-bridge.md#the-test) with the more conservative choice of $J$ in §1. **The test succeeds for every odd $m$ with at least two distinct prime factors, all drawn from $3,5,7,11,13,17$, in any positive exponents.** The finite calculation concerns only signs. It is independent of recurrence coefficients and the exponent of two.

Consequently, subject to the written binary lift, if $P,Q$ are coprime nonzero integers with $4\mid Q$ or $2\mid P$, and $P^2<4Q$, every $n=2^a m$, $a\ge0$, in this family with $n>2\pi c_a\sqrt Q$ has a prime outside $P^2-4Q$ first dividing $U_n$ to odd valuation. Here $c_1=2$, $c_a=1$ otherwise, and $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. This is a bound uniform in the exponents. The certificate does not prove separation for every prime support.

The reduction below applies to **any** finite support. It replaces a many-dimensional problem in the exponents by one squarefree test and finitely many one-dimensional problems. In each of those we give a sufficient test with periodic dependence on the exponent. It may be inconclusive.

![Two smaller tests share one residue condition](odd-rays.svg)

## 1. Two repeated primes cannot both be needed

Fix an odd squarefree $R$ with at least two prime factors. At any $m$ with radical $R$ write $q$ for its largest prime, $M=m/q^{v_q(m)}$. Let $J_m$ be the units modulo $m$ equal to one modulo $M$, enlarged to all units when $M>q+1$. The signatures are
$$
 S_{x,u}(y)=\lfloor xuy/m\rfloor-\lfloor xy/m\rfloor\pmod2
$$
for $1\le x<m$ and positive odd $u$ coprime to $m$. They are even and periodic modulo $m$ on the units. A missed prefix has a cutoff $K$, $0\le K\le(m-1)/2$, for which
$$
 \sum_{1\le y\le K,\ (y,m)=1}\big(S_{x,u}(y)+S_{x,u}(hy)\big)=0
 \quad\text{for all }x,u,\ h\in J_m .
$$
Empty and full prefixes are always missed. Separation asks that these be the only ones.

If $p^2\mid m$, put $W=m/p$. A miss descends to $W$ with cutoff
$$
 K_W=\min(K\bmod W,W-1-(K\bmod W)).
$$
Indeed use $x=p x'$ to lift any signature from $W$. The coprimality restriction is identical since the radicals agree. Every complete period cancels by pairing opposite positions, and a long final segment folds by the same pairing. The image of $J_m$ contains $J_W$. When $J_m$ is full this is surjectivity of reduction. Otherwise the complementary modulus for $W$ is unchanged or smaller, hence the smaller test also uses inertia. If $p=q$, a lift preserves the congruence modulo $M$. If $p\ne q$, prescribe one modulo $M$ and keep the given component modulo $q^{v_q(m)}$ by CRT.

Suppose $m$ is the least failed modulus with radical $R$. For each repeated prime $p$, the descended prefix must be empty or full. Its endpoint representatives are $1,(W-1)/2$, so
$$
                     K\equiv0,-1,(W-1)/2\pmod W.                 \tag{1}
$$
If $p,s$ are two distinct repeated primes, compare (1) at $W=m/p$ and $m/s$ modulo $m/(ps)$. The three choices reduce to $0,-1,-1/2$, distinct since $m/(ps)\ge3$. Therefore the branches agree. Their least common multiple is $m$, so $K$ is an endpoint or impossible. This contradicts failure.

For instance the two overlapping tests at $m=3^2 5^2$ force

```
                225
              /     \
            75       45
              \     /
                15
   choices    0   −1   −1/2    mod 15
```

Agreement at 15 determines the branch at 225. This is why a simultaneous search over all exponents can be avoided.

## 2. What is left on each prime ray

Test $R$ directly. Otherwise a minimal failure has $m=p^e T$, where $T=R/p$, $e\ge2$. Write
$$
 H=p^{e-2},\qquad W=pTH,\qquad m=pW .
$$
By (1) only the prefixes $0<y<rW/2$ need testing, $1\le r<p$. Indeed when $r$ is even, equality would be at a multiple of $W$, never a unit. When it is odd, the cutoff is $(rW-1)/2$. The excluded $r=0,p$ give endpoints.

**Inertia matters.** The following comparison requires $J_m$ to contain the kernel of reduction modulo $W$. This holds when $p=q$ or $M>q+1$. When $p\ne q$ and $M\le q+1$ we test $m$ directly instead. There are only finitely many such $e$ since $M=p^e T/q$. For example $3^2\cdot17$ needs a direct test.

For $b\ge1$, $p\nmid b$, and $0\le a<p$ put
$$
 F_r(x)=\sum_{0<y<rW/2,\ (y,m)=1}
           \left(xy+\left\lfloor\frac{2xy}{m}\right\rfloor\right)\pmod2 .
$$
A miss forces $F_r(b+2aW)=F_r(b)$ for all $a,b$. This uses the [odd telescoping lemma](OddTelescope.lean), checked in Lean for parity sums with a common adjacent difference. The summand of $F_r$ itself is **not** $S_{x,m+2}$, which contains an extra floor.

Choose $k$ with $bk\equiv2a\bmod p$ and take an odd positive lift $h$ of $1+kW\bmod m$. Then $h^p\equiv1\bmod m$ since $p\mid W$. For the sign $S_{2b,h}$, the sums over the prefix evaluated at $h^j y$ are all equal, using the miss for each kernel multiplier $h^j$. We may reduce $2b$ modulo $m$, as the difference of floors is unchanged modulo two and $p\nmid 2b$. Summing over $0\le j<p$ telescopes pointwise to
$$
 \lfloor 2bh^p y/m\rfloor-\lfloor 2by/m\rfloor\equiv0\bmod2.
$$
As $p$ is odd, the initial prefix sum is zero. This gives the claimed identity since $bh\equiv b+2aW\bmod m$ and the linear terms cancel. More generally **any** $b$ prime to $p$ gives
$$
 \sum_y\big(\lfloor(b+tW)y/m\rfloor-\lfloor by/m\rfloor\big)=0\bmod2
$$
for positive even $t$, using $S_{b,h}$ with $bk\equiv t\bmod p$. Indeed $h^p\equiv1\bmod 2m$ and $bh\equiv b+tW\bmod 2m$ by parity.

## 3. Why the answer is periodic

For $a\ne0$ denote by $C_s(j)$ the parity of the number of units $y$ with
$$
               0<y<jW/(2b),\quad y\equiv s\pmod p,
              \qquad 1\le s<p.
$$
Put $C_*(j)=\sum_s C_s(j)$. In the next sum take $s_u=(-u/(4a))\bmod p$ when $p\nmid u$. The difference $F_r(b+2aW)+F_r(b)$ is exactly
$$
 \sum_{s=1}^{p-1}\left\lfloor\frac{4as}{p}\right\rfloor C_s(rb)
 +\sum_{1\le u<rb,\ p\nmid u} (C_{s_u}(rb)+C_{s_u}(u))
 +\sum_{1\le u<rb,\ p\mid u} (C_*(rb)+C_*(u)).                 \tag{2}
$$
Indeed the linear terms cancel. In the shifted floor first take out $\lfloor4ay/p\rfloor$. The remaining crossings are the positive integers $u\le2by/W$ satisfying $u\equiv-4ay\pmod p$. The unshifted floor counts the same heights with $u\equiv0\pmod p$. Since $y<rW/2$, the last possible height is $rb-1$. Subtracting a **strict** lower count retains equality at the crossing.

For every $s,j$, $C_s(j)$ depends on $H$ only modulo $4b$. Remove the multiples of each prime of $T$ by inclusion-exclusion. The term for $d\mid T$ counts positive integers $v<jp(T/d)H/(2b)$ with $v\equiv s/d\pmod p$. Adding $4b$ to $H$ adds $2jp(T/d)$ to the upper bound, an even number of periods, preserving the parity. This proves the assertion also for the whole difference (2).

Thus for each fixed $b$ the exponent $e-2$ can be taken modulo $\operatorname{ord}_{4b}(p)$. Intersect the surviving pairs of exponent residue and $r$ for successive $b$, lifting the residue classes to the least common multiple of the periods at each step. An empty intersection excludes the whole ray, apart from any direct tests in §2. No inference is made from a long finite run of exponents.

## 4. Application at both parities

For the Lucas consequence let $m$ be odd with at least two distinct prime divisors and pass the conservative test of §1. Let $P,Q$ be coprime nonzero integers with $P^2<4Q$ and either $4\mid Q$ or $2\mid P$. For $n=2^a m$, $a\ge0$, put $c_1=2$ and $c_a=1$ otherwise. Then, subject to the [quarter obstruction](../even-indices.md), a witness exists whenever
$$
 n>\frac{2\pi c_a\sqrt Q}{\min(|P|,\sqrt{4Q-P^2})}.
$$
For $a=0,1$ the proof needs no quarter obstruction. The denominator is at least one, and at least two when $P$ is even.

Here are the changes to [the binary lift](quarter-bridge.md). The hypotheses imply $Q>1$ and the root ratio is nontorsion since its trace is nonintegral. At every sampled level put $P'=V_t=\alpha^t+\beta^t$, $Q'=Q^t$, using $t=1$ for odd $n$. If $P$ is even then $P'$ stays even by $V_{2s}=V_s^2-2Q^s$. A witness is always odd in this case since two divides the discriminant. Thus the order transfer for even levels still applies.

Use $B=P'^2-Q'(2+z+z^{-1})$ where $z$ is primitive of order the current level. When $P$ is even normalize it to
$$
 B'=B/(\epsilon(2+z+z^{-1})),\qquad \epsilon\in\{-1,1\},\quad \epsilon\equiv-Q'\pmod4 .
$$
The trace factor $(1+z)(1+z^{-1})$ is totally positive and a unit. Indeed $-z$ has order divisible by at least two distinct primes, so the cyclotomic polynomial of that order takes value one at one. Thus $B'\equiv1\bmod4$, with unchanged finite valuations and signs at most globally complemented. When $4\mid Q$ take $B'=B$.

At the base level $m$ or $2m$, the norm and order calculation of the binary lift leaves only the possible exceptional prime over $q$. At odd $m$ its reduced root has order $M$, so $M>q+1$ already rules it out. At $2m$ the corresponding order is $2M$. Thus $J_m$ of §1 always suffices. The quotient $hB'/B'$ for $h\in J_m$ has even valuations at odd places and is one modulo four at dyadic places. Its reciprocity comparison with the sine units gives the test of §1. At $m$ the negative signs of $B$ are the prefix $y<m\theta$ in the usual embedding labels, where $\theta=\arccos(|P|/(2\sqrt Q))/\pi$. At $2m$ use the suffix in the binary lift with the sampled angle. Either way a successful test forces constant signs.

For higher levels the same folding argument applies to $B$. At a wrong quarter, the signs of $B'$ are negative either on the upper quarter or on the lower one. Use the identity in the first case and $z\mapsto-z$ in the second. Thus the [quarter exclusion](quarter-bridge.md#excluding-the-quarter-at-every-higher-level) applies without modification after this choice. This forces constant signs all the way up.

At odd $n$ the extreme representative labels are $1,(n-1)/2$. At even $n$ they are $1,n/2-c_a$. Consequently at any failure either $n\theta<1$ or $n(1/2-\theta)<c_a$. Both $\pi\theta$ and $\pi(1/2-\theta)$ are at least $\min(|P|,\sqrt{4Q-P^2})/(2\sqrt Q)$ by the sine inequality. This proves the stated bound.

### Two additional classes by sampling

For the 57 supports above, two elementary transfers also give the following bounds. The same argument works on any other support once separation has been verified at the indicated sampled odd part.

* If $Q\equiv2\pmod4$ and $a\ge2$, the bound $n>4\pi c_{a-1}Q$ suffices. Sample at stride two, giving the index $n/2$ with even index retained, coefficients $P^2-2Q,Q^2$ and discriminant $P^2\Delta$. Apply §4 with denominator bounded below by one.
* If $PQ$ is odd and $9\mid m$, the bound $n>6\pi c_a Q$ suffices. Sample at stride three, giving $n/3$ with the same prime support. The new coefficients are $P(P^2-3Q),Q^3$ with the first even, and discriminant $\Delta(P^2-Q)^2$. The denominator in §4 is at least $\sqrt Q$. Indeed $|P(P^2-3Q)|$ is at least $\sqrt Q$ if $P^2\ge Q$ by integrality and nonvanishing, and at least $2Q$ otherwise. Likewise $|P^2-Q|\sqrt{4Q-P^2}$ is at least $\sqrt Q$ if $P^2\le2Q$, and greater than $Q$ otherwise.

Combining the four coefficient classes, **every** coprime nondegenerate sequence with nonreal roots has a witness when $36\mid n$, $n>8\pi Q$ and the odd part is on one of the 57 supports. If $72\mid n$, $n>6\pi Q$ suffices. The denominator estimates use the absolute value of the sampled first coefficient, so no sign choice for the roots is needed.

In both cases retain the original assumptions of coprimality, nonzero integral coefficients and negative discriminant. Also require a nontorsion root ratio, excluding the odd case $Q=1$. This ensures nonvanishing of the sampled expressions. The new coefficients remain coprime by reducing the first modulo primes dividing $Q$. For a stride $s=2$ or $3$, the sampled witness is odd and misses $Q\Delta U_s$. Its original rank $d$ satisfies $d/\gcd(d,s)=n/s$. Since $s\mid n/s$, necessarily $d=n$, and the valuation is unchanged by the sampling identity. This last argument is why a single factor of three would not suffice for the second transfer.

## 5. Reproduction

Run [audit_odd_rays.py](audit_odd_rays.py) with Python 3.9 or later and assertions enabled. The script first checks (2) against direct sums in 94 small cases. It tests the 57 squarefree supports and the three extra moduli 99, 117 and 153 directly using the definition. It excludes all 186 rays by (2). The largest last multiplier $b$ used is 20 and the largest final period is 240. Search caps in the code merely skip potential tests. Success requires every proper prefix or every exponent-residue and cutoff pair to have an explicit detecting comparison.

The same script checks 2,629 individual Lucas terms separately by stripping the discriminant and all factors shared with terms at maximal proper divisors, then testing the remaining part for a nonsquare. These comprise 1,444 with even $P$, 686 with $4\mid Q$, 212 using stride two and 287 using stride three. They provide diagnostic examples only.

The unresolved general problem for mixed supports is to prove separation at every odd squarefree modulus and to exclude the single-repeat cutoffs of §2 uniformly, including the inertia cases. The two-repeat argument then handles all other exponents.

## 6. Why only finitely many odd moduli can fail on any fixed support

There is also a qualitative complement to the explicit certificate. For every fixed finite set of odd primes, **all sufficiently large odd moduli formed from them separate**. Here the conclusion is for the elementary prefix test itself and every cutoff, independently of any sequence. The proof below does not compute a threshold. Previous [fixed-support work](fixed-primes.md) already gives eventual witnesses by other means. Dummit, Dummit and Kisilevsky [Theorem 2](https://arxiv.org/abs/1809.02185) give strong fixed-support bounds on the deficiency of full unit signatures. Here we can use just the translates of one sine unit.

Suppose we have infinitely many misses with moduli tending to infinity. Pass to a subsequence with fixed support and every exponent constant or tending to infinity. Write $L$ for the nonempty set of primes with growing exponents and $D=\prod_{p\in L}p$. We may suppose $D^2\mid m$. In $G=(\mathbb Z/m)^\times/\{\pm1\}=T\times A$ with $T$ the Sylow 2-subgroup, we have $|T|$ bounded and
$$
 A=A_0\times\prod_{p\in L} C_{p^{v_p(m)-1}}
$$
with $A_0$ fixed. This is the usual unit group decomposition by CRT, with the displayed cyclic groups coming from the principal units. Let $J_p$ be the subgroup of order $p$ in the corresponding cyclic group. It is the kernel at $m/p$. For all sufficiently late moduli, $J_m$ in §1 contains every $J_p$ with $p\in L$. Indeed if any smaller prime grows, $M>q+1$ eventually. Otherwise only the largest prime grows.

We claim that on **every** character of $A$ nontrivial on each $J_p$, the sign word of $E_a$ has nonzero scalar evaluation after summing over $T$, for a fixed sufficiently large prime $a$ outside the support. Here $E_a$ is the sine unit in [Sparse sign survival](sparse-sign-survival.md). To see this, use a fixed subgroup
$$
 H=A_0\times\prod_{p\in L} C_{p^{b_p}}
$$
inside $A$. Choose each $b_p$ so large that the order of 2 modulo $p^{b_p}$ has strictly larger $p$-valuation than the orders at the exponent of $A_0$ and at the other prime-power factors. This is possible because the order modulo $\ell^b$ for $\ell\ne p$ divides $(\ell-1)\ell^{b-1}$, and the order modulo $p^b$ eventually multiplies by $p$ at each step, by binomial expansion.

The extensions to $A$ of the Frobenius orbit of the restricted character on $H$ form a **single** orbit. In fact its order on each displayed cyclic factor is maximal by nontriviality on $J_p$. Thus the least common multiple of the component Frobenius lengths grows by exactly $|A/H|$, the number of extensions. In the binary group algebra of $H$ take the idempotent of that restricted orbit. Concretely sum the primitive character idempotents over the orbit over the algebraic closure of the binary field. Squaring coefficients permutes these idempotents so the sum is binary. Embedded via the subgroup, this selects exactly the extensions just described. Multiply the sum by the sum of $T$. The resulting nonzero element has at most $|H||T|$ terms. Take $a>|H||T|+1$ outside the support. By the mixed-sign theorem, this element cannot kill the sign word at sufficiently late moduli. But multiplication by the $T$-sum reads exactly its scalar sum on each $T$-fiber, repeated across that fiber. Nonvanishing on one character of the orbit implies it on every character by Frobenius. This proves the claim.

In each such character component the sign word is now a unit of the group algebra of $T$ over the algebraic closure, since its augmentation is nonzero and the augmentation ideal is nilpotent. This also holds for the inverted word. The missed condition says every $J_m$-difference of the prefix word $V$ has zero correlation with every translate of that sign word. Hence those differences vanish on the indicated components. Some element of $J_p$ acts by a scalar different from one there, so $V$ itself vanishes there. Equivalently
$$
 \prod_{p\in L}\left(1+\sum_{h\in J_p} h\right)V=0
$$
over the binary field.

For completeness, restrict to the grid of unit positions $j+k m/D$ for $k\bmod D$, starting at any unit $j$. Each $J_p$ sums the translations by multiples of $D/p$ on this grid. At a primitive $D$th root in characteristic two all these sums vanish, so the polynomial of the restricted word vanishes there. Its cyclic difference also vanishes. But a nonconstant arc on a circle has just two changes, whose two monomials cannot cancel at a primitive root. Each grid is constant. An all-one grid would require the arc radius to be at least $(D-1)/(2D)$ on the unit circle, and every grid comes within $1/(2D)$ of zero. Thus all grids agree. This contradicts a proper prefix, finishing the proof.
