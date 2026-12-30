# What a returning prime forces on overlaps

**Proof draft for independent review.** Let $P,Q$ be nonzero coprime integers, $Q\equiv2\bmod4$, and $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$. We want a prime outside $P^2-4Q$ first dividing the sequence at $n$, to odd order. Call this a witness.

Write $n=2^cN$ with $N$ odd, $m=\operatorname{rad}N=Mq$ with $q$ the largest prime and $M\ge5$. No bound is imposed on the number or multiplicities of the primes of $N$. Work in the remaining complex cases of [the sign reduction](separated-signs.md#1-just-one-possible-old-prime), so $P^2<4Q$ and $n$ is outside $m,2m,4m$.

Let $h=(m-1)/2$, $G=(\mathbb Z/m)^\times/\{\pm1\}$. A missing witness gives a folded cutoff $0\le K\le h$ as in [the sign reduction](separated-signs.md#2-a-short-sum-of-interval-indicators). On $G$ write
$$
 F(x)=[|x|_m\le K],\qquad A(u)=\sum_{x\in G}F(x)F(ux)\pmod2.
$$
Here $|x|_m$ is the magnitude of the least absolute residue. Let $E$ be the parity of the valuation at $q$ of the homogeneous cyclotomic factor $C_n=\Phi_n(\alpha,\beta)$ in the two characteristic roots.

**Overlap law.** Write $I$ for the subgroup whose representatives are $\pm1\bmod M$. For $b\in I$ choose its sign to give $1\bmod M$ and let $\chi(b)$ be zero or one according as this representative is a square or nonsquare modulo $q$. Then
$$
             A(ub)+A(u)= E[u\in I]\chi(b).                 \tag{1}
$$
In particular two multipliers agreeing modulo $M$ outside $\pm1$ have identical overlap parity even in the presence of a returning prime.

**Uniform consequence.** For each fixed $\varepsilon>0$, for all sufficiently large $m$ depending only on $\varepsilon$, an interior cutoff $0<K<h$ must satisfy
$$
  X:=\min(K,2(h-K)-1) >
       m^{2/3-\varepsilon}/B^{1/3},\qquad
       B=\begin{cases}1&E=0,\\ M&E=1.\end{cases}             \tag{2}
$$
Moreover $X>\sqrt m/10$ in both cases. This is a necessary condition on a missing witness, with no signature or inversion assumption. The [older power gap](power-gap.md) gives larger gaps for bounded numbers of primes and $E=0$. Here even the number of distinct primes can grow. There is no conclusion from (2) for a cutoff well inside the interval.

![At modulus 205 two multipliers have opposite overlap parity despite agreeing modulo five.](inertia-overlap.svg)

## 1. Pair one difference with the original element

Use $Z$ of [the sign reduction](separated-signs.md#1-just-one-possible-old-prime) in the real cyclotomic field of conductor $m$. Its signs give $F$ up to a common multiplicative translate and possibly a complement. These operations preserve $A$, since $|G|$ is even. It is one modulo four, and every finite valuation is even except possibly at one degree-one place $\mathfrak p$ over $q$ with parity $E$.

For $b\in I$ put $D=\sigma_b Z/Z$. At odd places its valuations are even because $\sigma_b$ belongs to inertia at $q$ and fixes the exceptional place. At two it is one modulo four. Pair **$D$ with $\sigma_u Z$** by Hilbert reciprocity. Using two differences would lose the term detecting $E$. The two real overlaps are $A(u/b)$ and $A(u)$, so to obtain (1) start with $b^{-1}$, which has the same character.

The dyadic symbols are trivial by the unramified quadratic algebra argument. Odd-place symbols are trivial outside the possible exceptional place of $\sigma_u Z$. When $E=1$ the decomposition group at $\mathfrak p$ is exactly $I$, since the residue degree is one and the inertia subgroup acts on the $q$ component only. At any place $\mathfrak p'$ above $q$ we have
$$
                     D\equiv b^{v(Z)}\pmod{\mathfrak p'}
$$
using its normalized valuation $v$ and the chosen representative of $b$. Indeed in the full cyclotomic field $\zeta_q-1$ is a uniformizer at $q$ and its conjugate divided by itself reduces to $b$. The extension from the real field is unramified there since complex conjugation is not in inertia ($M>2$). Inertia fixes the reduction of the unit part. Thus the odd local symbol contributes $\chi(b)$ exactly when $u\in I$, and zero otherwise. This proves (1). When $E=0$ pairing $Z$ itself with each conjugate also gives $A(u)=0$ throughout.

## 2. A short interval reads the overlap directly

Use the shorter of the original prefix and the complement multiplied by $-2$. The latter has positive representatives $m-2j$ for $K<j\le h$ coprime to $m$. Thus we can compute the same $A$ on
$$
 S=\{1\le j\le X:\gcd(j,L)=1\},
$$
where $L=m$ on the ordinary list and $L=2m$ on the odd list. For a positive odd multiplier $s$ coprime to $m$ with $(s+1)X<m$,
$$
              A(s)=\#\{j\le X/s:j\ge1,\ (j,L)=1\}\bmod2.       \tag{3}
$$
Indeed $sx\equiv\pm y\bmod m$ with $x,y$ in the list forces $sx=y$. In the ordinary list we may also use even $s$.

At $m=205$, $M=5$, take the hypothetical ordinary cutoff $K=8$. Multipliers $7,17$ agree outside the two special classes modulo five, yet (3) gives one hit and no hits. Thus the cutoff is impossible even without knowing $E$.

## 3. A first lower bound

Put $T=2^{\omega(2m)}=m^{o(1)}$, uniformly since a product of $k$ distinct primes is at least $k!$. In any half-open interval of length $Y$ the count of integers coprime to $2m$ is at least $Y/T-T$, by inclusion-exclusion and $\varphi(2m)/(2m)\ge1/T$. In particular intervals of length at least $2T^2$ contain a unit.

Suppose $X\le\sqrt m/10$. For $E=0$, use the largest element of $S$ as multiplier. Its sole hit is at 1, contradicting $A=0$.

If $E=1$, then $M\mid q\pm1$ by reduced order, so $q\ge M$ since both are odd. Equation (1) at $u=1$ forces precisely $(q-1)/2$ odd overlaps on $I$. Each ordered pair in $S^2$ provides only one multiplier. Thus $X\ge\sqrt{(q-1)/2}$, growing at least as fast as a constant times $m^{1/4}$.

There is an odd unit $s$ in $(X/2,X]$ outside $\pm1\bmod M$. If $M\ge8T$, the two forbidden progressions cost at most $X/M+2$ against the lower bound $X/(2T)-T$. If $M<8T$, take the odd progression $2\bmod M$ of step $2M$, excluding multiples of $q$. Its length in the interval tends to infinity, and every $q$ consecutive terms contain just one excluded multiple. Now choose $s'$ among the first two members of $s+2M\mathbb Z$ above $X$, avoiding $q$. Since $M\le\sqrt m$ and $s'\le X+4M$, both multipliers satisfy (3) for large $m$. Their counts are one and zero, contradicting (1). This proves the first bound.

## 4. Place the jump at a unit

Suppose now $\sqrt m/10<X\le m^{2/3-\varepsilon}/B^{1/3}$. Put
$$
                  R=16BT^2,\qquad V=\sqrt{X/R}.
$$
Then $B\le1000\sqrt m\,m^{-3\varepsilon}$, so $V$ grows faster than any fixed power of $T$. Choose an integer $j\in[V,2V]$ prime to $2m$. Consider the intervals
$$
               (X/(j+1), X/j],\qquad (X/j,X/(j-1)] .
$$
Each has length at least $R/6$ for large $m$. In the case $E=0$ choose an odd unit in each by the preceding count. In the case $E=1$ choose one in each from the odd progression $2\bmod M$, avoiding $q$, possible since each interval contains at least two consecutive members of the progression.

Both multipliers are at most $2\sqrt{XR}$, and
$$
               X\sqrt{XR}=4T\sqrt{BX^3}\le 4Tm^{1-3\varepsilon/2}=o(m).
$$
So (3) applies. The two counts differ by exactly the unit $j$, impossible since the parities must agree in both cases. This proves (2).

The argument does not exclude a returning prime at every cutoff. The [checks](audit_inertia_overlap.py) concern the elementary counting and group identities. The local calculation is a paper argument. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and verification.

## 5. A test at the smaller primes alone

Push $F$ down to $G/I$ by summing on each coset modulo two. Call the result $Y$. Its overlap with a translate by $uI$ is exactly $\sum_{b\in I} A(ub)$, by expanding the two coset sums. Since $|I|=q-1$ is even and exactly half its elements are nonsquares, (1) gives
$$
  \sum_{z\in G/I}Y(z)Y(uz)
       =E[(q-1)/2\text{ odd}]\,[u\in I]\pmod2.                  \tag{4}
$$
In particular for a returning $q\equiv3\bmod4$ the translates of $Y$ form an orthonormal basis over the binary field. This gives a test whose dimension is independent of $q$ and of all exponents.

For $M=p$ prime, put $D=\min(K\bmod p,p-1-(K\bmod p))$, $J=\lfloor K/q\rfloor$. In the returning case $q\equiv\pm1\bmod p$, so $Y$ is just the interval of pairs strictly above $\min(D,J)$ through $\max(D,J)$. Indeed complete blocks modulo $p$ count each opposite pair twice, and deleting multiples of $q$ removes the first $J$ pairs. For $q\equiv3\bmod4$ these lengths must therefore differ by an odd number. One cannot conclude they differ by exactly one from (4) alone. For example at $p=19$ the interval $2,3,4,5,6$ has odd weight and even overlaps at all nonidentity shifts.

[InertiaOverlap.lean](InertiaOverlap.lean) proves the reduction from a modular hit to an integer equality under the shortness bound and the exact change of one between two counts once the two multipliers have been located. The arithmetic law, sieve and asymptotic estimates are outside this Lean check.

~~~sh
python3 audit_inertia_overlap.py
bash verify_inertia_overlap.sh | diff - inertia-overlap-lean.txt
~~~
