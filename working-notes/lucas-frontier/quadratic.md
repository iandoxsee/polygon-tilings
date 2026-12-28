# Nonsquare second coefficients at odd multiples of a discriminant

**Proposed extension for review.** Assume $4\mid P$, $Q=h^2D$ with $h$ odd and $D>1$ squarefree, $D\equiv1\bmod4$, $\gcd(P,Q)=1$ and $P^2>4Q$. In $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$ we claim a primitive prime away from $P^2-4Q$ of odd multiplicity at every **odd multiple $m>5$ of $D$**. This covers, for example, $(P,Q)=(8,5)$ at $15,25,35,45,\ldots$. We make no assertion here at index 5.

The crucial change from [the square case](even/all-odd.md) is a sign that depends on the embedding. A single floor difference can now pick up a character. A second difference removes the character. [QuarterObstruction.witness](../lean/FirstPrimes/QuarterObstruction.lean) proves the resulting obstruction for all odd squarefree composite levels in Lean. The number-field argument and prime-power branch below are written mathematics.

## 1. The conductor

We can assume $P>0$ by alternating signs. It suffices to consider squarefree $m$, and also $m=25$ for powers of five with $D=5$. Indeed let $k=\operatorname{rad}(m)$, replacing $k$ by 25 in the power-of-five case, and write $m=rk$. Sample every $r$ terms. Then $P'=V_r$ is divisible by $P$ since $r$ is odd, $Q'=Q^r$ has the same squarefree part, and $P'^2-4Q'=(P^2-4Q)U_r^2>0$. Coprimality follows from $V_r\equiv P^r$ at primes dividing $Q$. Each prime of $r$ divides $k$, so a witness at $k$ in the sampled sequence gives one at $rk$ by [Stride.exact_transfer](../lean/FirstPrimes/Stride.lean). For the rest of the proof use $m$ for the reduced level.

Put $\zeta=\exp(2\pi i/m)$, $\xi=\zeta+\zeta^{-1}$, $K=\mathbb Q(\xi)$ and $H=|h|\sqrt D$. The quadratic Gauss sum for the primitive even character $(\cdot/D)$ has square $D$ and lies in $K$ since $D\mid m$. Thus $H$ is integral, $H^2=Q$, and the automorphism indexed by a unit $j$ sends $H$ to $(-1)^{\chi(j)}H$ for the additive bit $\chi$ of this character. This is why the condition on the conductor matters.

Let $B=P+H\xi$. It is totally positive. Multiplying by $P-H\xi$ gives $P^2-2Q-Q(\zeta^2+\zeta^{-2})$. By pairing inverse roots and permuting by doubling, the product of the two norms is the homogeneous cyclotomic factor $A_m=\beta^{\varphi(m)}\Phi_m(\alpha/\beta)$, where $\alpha,\beta$ are the characteristic roots. Both factors are units at 2 since $\xi$ is a unit at odd conductor.

## 2. Primes of the norm

At a prime over $\ell$ dividing $B$ one has $\ell\nmid Q$ by coprimality. The reduction $z$ of $\zeta$ has odd order $e=m/\ell^{v_\ell(m)}$. The reduced roots are $-Hz,-Hz^{-1}$ and their ratio has order $e$. In particular $e\mid \ell\pm1$ by Frobenius, including the case $e=1$. The unordered pair of root ratios determines $\{z,z^{-1}\}$ uniquely, since squaring is injective on roots of odd order. Therefore $z+z^{-1}$ has a single value in $\mathbb F_\ell$, independent of the place dividing $B$. As $\mathcal O_K=\mathbb Z[\xi]$, there is a unique such prime, of residue degree one. It cannot divide the opposite factor, since $z+z^{-1}\ne0$ in odd characteristic. Nor can a different prime over the same $\ell$ divide that factor, by the same uniqueness of the trace.

If $\ell\nmid m$ this gives the full exponent in $U_m$ at a primitive prime away from the discriminant. If $\ell\mid m$ it must be the largest prime $q$ of $m$, since every odd prime factor of $\ell\pm1$ is smaller than $\ell$. Consequently at a failure all prime-ideal valuations of $B$ are even except possibly one above $q$. That possibility requires $q\nmid Q$, $m$ squarefree, $d=m/q$ divisible by $D$, and $q\equiv\pm1\bmod d$.

## 3. Remove the extra signs

For odd $x$ with $m\nmid x$ and positive odd $u$ prime to $m$, use the real unit $E(x,u)$ of [the square case](even/all-odd.md). Its sign bit at the positive representative $j$ of a unit modulo signs is
$$
 L_j(x,u)=\lfloor jxu/m\rfloor-\lfloor jx/m\rfloor\bmod2.
$$
The bit is periodic in $j$ modulo $m$ and invariant under reflection. Compare $B$ with $H\xi$ by Hilbert reciprocity against $E(x,u)$. Their quotient lies in $1+4\mathcal O$ at each dyadic place because $4\mid P$ and $H\xi$ is a dyadic unit. At infinity the bit is
$$
 T(x,u)+C(x,u)=
 \sum_{j\in G}\big([4j>m]+\chi(j)\big)L_j(x,u),
 \qquad G=(\mathbb Z/m)^\times/\{\pm1\},
$$
where $T$ is the upper-quarter contribution and $C$ the character contribution. At odd finite places the reference contributes a bit $R(x,u)$ depending only on $u$ and $\gcd(x,m)$. Indeed the ideal of $H\xi$ is Galois invariant, and replacing $x$ by a unit multiple conjugates $E$, permuting the local symbols with their valuations. Thus at a failure
$$ T(x,u)+C(x,u)=R(x,u)+J(x,u), $$
where $J$ is zero except for a possible symbol at the one old prime above $q$.

Even this last symbol depends only on the gcd class for fixed $u$. If $d\mid x$, use the geometric sum for $E$ at the old prime, which gives $u$. Otherwise $m\nmid qx$ and replacing $x$ by $qx$ applies Frobenius there, so $J(x,u)=J(qx,u)$. Now $T(qx,u)=0$ by the interval cancellation in [§1](even/all-odd.md) since $q\equiv\pm1\bmod d$. Also $C(qx,u)=0$ because $\chi$ factors through $d$ and each fiber over the group modulo $d$ has $q-1$ elements. Hence $J(x,u)=R(qx,u)$ in this case. This establishes the assertion, using the failure hypothesis throughout.

Two residues of equal gcd with squarefree $m$ differ by a unit multiplier. Choose it at each prime separately, using one at primes where both vanish, then apply CRT. If $x'=v x\bmod m$ for a unit $v$, relabeling gives
$$
 C(x',u)+C(x,u)=\chi(v)\sum_{j\in G}L_j(x,u).
$$
At squarefree composite $m$ the last sum vanishes. For nonunit $x$ the summand descends to the proper level $m/\gcd(m,x)>1$, with even fiber size. For unit $x$ it suffices to set $x=1$. The product of the conjugates of $E(1,u)$ is the norm from $K$ of a unit. To compute its sign, write
$$E(1,u)=\sigma_u(W)/W,\qquad W=\zeta^{-a}(1-\zeta),\quad 2a\equiv1\bmod m.$$
Here $W$ is purely imaginary. More explicitly, the sign of that product is the permutation sign of multiplication by $u$ on the full unit set modulo $m$. Indeed $W$ takes opposite imaginary values at opposite representatives, and the permutation of the pairs is even on the full set. By CRT each single-prime permutation is repeated an even number of times, giving sign $+1$.

Therefore $T(x,u)$ depends only on $\gcd(x,m)$ for fixed $u$. All representatives of $u$ may be taken positive by periodicity modulo $2m$. This contradicts the [machine-checked second-difference theorem](../lean/FirstPrimes/QuarterObstruction.lean).

## 4. Prime conductor

Now $m=D=p\ge13$ is prime, so there is no old prime and $\chi$ is the Legendre bit. By the same permutation argument (or Gauss's lemma), the full sum of the $L_j$ is $\chi(u)$. Put $F(x)=\sum_{j>p/4}\lfloor jx/p\rfloor\bmod2$ over the usual positive representatives, using odd lifts. Comparing the preceding sign identity at $x$ and 1 gives
$$ F(xu)+F(x)+F(u)=\chi(x)\chi(u). $$
We have $F(1)=0$. Write $I(c,e)$ for the centered sum of [§2 of the odd-index draft](even/all-odd.md), $J=I(1,1)$, and put $f(x)=F(2x)+F(2)$ with odd lifts. By the quarter identity before (B) there, scaling by 2 and comparing $2x$ with 2 gives
$$ I(c,e)\equiv J+f(c/e)\pmod{2\mathbb Z_{(2)}} $$
for units $c,e$. Also $f(x)=F(x)+\chi(2)\chi(x)$, so it has the same second difference as $F$.

For a nonidentity square $c$, apply the **signed** four-term identity at $(c,1)$. We have $f(1/c)=f(c)$ and $f((c-1)/c)=f(c-1)+f(c)$. Thus $2J+f(c)\equiv0$. This would make $f$ constant on all nonidentity squares. Yet $f(t^2)=\chi(t)$, and one can choose both a square and a nonsquare $t$ outside $\{\pm1\}$ since $p\ge13$. This is impossible.

## 5. The remaining level 25

Here $D=5$. For $u=3,7$ and $x=1$, the two reference contributions are equal. At 5 the geometric sums reduce to $u$, and 3 and 7 are both nonsquares modulo 5. Away from 5, the remaining valuations of $H\xi$ come from the rational integer $|h|$. Their product of symbols is determined prime by prime by the norm of $E(1,u)$, by the finite-field norm formula for quadratic characters (these primes are unramified). Both norms are $-1$ directly. On $j=1,2,3,4,6,7,8,9,11,12$ the floor sums $\sum_j\lfloor uj/25\rfloor$ are 3 and 13 respectively. There is no old prime. But the actual real bits differ. The support of $[4j>25]+\chi(j)$ modulo two consists of $2,3,9,11$, giving restricted sums 2 and 5. This completes the proposed proof.

See the [review of the initial draft](review/quadratic.md) and [companion argument at even multiples](even-quadratic.md).
