# Mixed orders and an exact obstruction at a fixed modulus

[Lean support theorem](MixedSupport.lean) · [Pascal construction](DifferenceOrder.lean) · [Explicit progression](deterministic-checks.txt) · [Checker](check_difference_order.py)

**Paper proof for review.** The earlier [prime pool](local-words.md) excludes every prime invisible in an odd cyclic quotient. A second coordinate lets us retain such primes, even mixed with arbitrarily many visible primes. We characterize exactly when the binary index vector vanishes for this family of moduli. The general Lucas problem still requires moving past any fixed collection of orders.

## 1. Statement

Fix $h\ge3,b\ge2,A,B\ge0$. Put $L=3^b$, $M=2^h L$, $N=3^{b-1}$ and $J=2^{h-2}$. Use
$$
 G=(\mathbb Z/M)^\times/\{\pm1\}=S\times C_N,\qquad S\simeq C_J\times C_2.
$$
Indeed the two unit groups have structures $C_2\times C_J$ and $C_2\times C_N$. Only the simultaneous sign is factored out. Write $[u]$ for the basis element indexed by the folded class of a unit in the group algebra over $\mathbb F_2$.

Consider
$$
 n=2^c3^a m>30,\quad 0\le c\le B,\quad 0\le a\le A,\quad
 (m,6)=1,\quad m\text{ having at least two distinct prime divisors}.
$$
Call $p\mid m$ exceptional if $p\equiv\pm1\bmod L$. Form the following short product, with the empty product equal to 1.
$$
     E_m=\prod_{p\mid m,\ p\text{ exceptional}}(1+[p])\ \in\mathbb F_2[S].
$$
All prime products here use distinct primes.

**Claim.** For a density-one subset of eligible coefficient pairs there is a finite batch of auxiliary primes detecting $C_n$ as a nonsquare simultaneously for every such $n$ with $E_m\ne0$. All tests see $-1$ as a square. For real roots these indices have witnesses by [Return](../sieve/return-rank.md). For nonreal roots they have witnesses whenever the largest prime of $m$ does not divide $C_n$. Alternatively, given $\epsilon>0$, one may guarantee witnesses for both root types by excluding a set of relative prime density less than $\epsilon$ from the **largest prime only**. This set can depend on the pair. There is no restriction on exponents in $m$.

Use the signed expanding boxes or either fixed nonzero coefficient line of [Local supply §4](local-supply.md). Parameters are fixed before the density limit. Density one in the entire box alone says little about nonreal pairs. The same CRT proof works separately in the nonreal region, as explained below. There are also positive-density congruence families. The proof of the density assertion uses Chebotarev for fixed fields. The progression in §5 needs no such input.

A convenient sufficient condition is
$$
   \sum_{p\mid m,\ p\equiv\pm1\bmod L} 2^{v_2(p^2-1)-3}<J.                 \tag{1}
$$
Indeed project $S$ onto $C_J$, using powers of 5 up to sign modulo $2^h$. In $\mathbb F_2[X]/X^J$ the generator is $1+X$. Each exceptional factor has lowest power equal to its weight if the weight is below $J$, by the [valuation calculation](difference-order.md). The leading monomials multiply without cancellation. Condition (1) does not charge any other prime. It may be weakened by retaining the extra sign. For example $h=4,b=2,p=17$ has weight 4 but is nonidentity in $S$ since $17$ is $+1\bmod16$ and $-1\bmod9$. With 17 as the sole exceptional prime the test still works.

## 2. Why this is exact

Put $w=m/\operatorname{rad}(m)$ and $v=[w]\prod_{p\mid m}(1+[p])$. Let $T=\langle t\rangle$ be the order-three subgroup in the odd factor and $e=1+\sum_{t'\in T}[t']$. Multiplication by $e$ projects onto words with even sum on each $T$-orbit, with kernel the words constant on such orbits. Then
$$
                v\ne0\quad\Longleftrightarrow\quad ev\ne0
                         \quad\Longleftrightarrow\quad E_m\ne0.
$$
The translated exceptional product is supported on one $S$-fiber, disjoint from its translate by $t$. If nonzero it is not $T$-invariant. Every other prime has nonzero image in $C_N$, hence some power equals $t$ in the full group by coprimality of the Sylow orders. If $(1+[p])F$ is $t$-invariant then $(1+[t])F$ is $p$-invariant, hence $t$-invariant. Summing the latter word around each triple gives zero, so it is zero. Thus $F$ itself was invariant. A zero exceptional product plainly kills everything.

[MixedSupport.exact_support](MixedSupport.lean) proves the equivalence between a nonzero exceptional product and unequal entries on some final triple, for arbitrary actions with the indicated power, commutation and fiber hypotheses. Multiplication acts on coefficient functions by inverse translations. The group identifications above are paper steps. A detecting row can be just the sum of two point masses within that triple. All these rows belong to the image of $e$.

There is also a direct construction ignoring the extra sign under (1). In the two cyclic coordinates $x,y$ take $\binom{x}{W}\bmod 2$ times the indicator of $\{0,N/3\}$ in $y$, where $W$ is the left side of (1). Take all translates in $y$. The exceptional differences leave the second word alone after turning the first into 1. The other differences preserve nonperiodicity under $N/3$. See DifferenceOrder.mixed and pascal_correct. For $N\ge27$ the [sparse construction](reachable-lean.md) also works in the second coordinate.

## 3. Producing actual local rows

For fixed $a,c$ put $d=2^{\max(c-1,0)}3^{\max(a-1,0)}$, $M'=dM$. Choose an auxiliary split prime $\ell\equiv1\bmod 2M'$ with root ratio $g$ of order $M'$ and put $\zeta=g^d$ in the residue field. Write $u=1$ for $c=0$, $u=1+M/2$ otherwise. The required row is the nonsquare bit of
$$
   B_j=(1-\zeta^{uj})\begin{cases}
                    1 & a=0,\\
                    (1-\zeta^{3uj}) & a>0
                  \end{cases}
    \qquad (j\in G).
$$
It is well defined since $-1$ and $\zeta$ are squares. None of the factors vanish. Möbius inversion gives $[C_n]_\ell=\langle [B]_\ell,v\rangle$. Indeed the two levels at 2 combine to $1+\zeta^j$ when $c>0$, equal to $1-\zeta^{uj}$ for odd $j$. The two levels at 3 give the extra factor, since reciprocal factors have the same bit. The homogeneous scaling exponent $\varphi(n)$ is even.

We show every row in $e\mathbb F_2[G]$ can be prescribed. Work now with complex roots of unity, $\zeta=\exp(2\pi i/M)$. Take $K=\mathbb Q(\mu_{2M'})$, optionally adjoining square roots of fixed positive integers. It is Galois and $K=F(i)$ with $F$ totally real. For a vector $z$ put $B_z=\prod_{j:z_j=1} B_j$ in $K$, choosing any representatives. We need
$$
                 B_z\in K^{\times2}\quad\Longrightarrow\quad ez=0.       \tag{2}
$$
Changing representatives multiplies by squares. Apply a lift of $\zeta\mapsto\zeta^5$ and divide by the original product. For each exponent $r$ normalize the quotient to the real number
$$
     D(r)=\zeta^{-2r}(1-\zeta^{5r})/(1-\zeta^r).
$$
The normalization is a square. Thus if $B_z$ is square, the corresponding product of $D$'s is real and square in $K$. Its signs at all embeddings are identical, since a square root lies in $F$ or $iF$. All embeddings of the cyclotomic subfield extend. Equivalently the correlation of $z$ with the sign-bit row $R(j)$ of $D(uj)$, times $D(3uj)$ if needed, is constant.

**The crucial unit calculation.** Put $\mathcal D=\mathbb F_2[G]$. The ring $e\mathcal D$ is the group algebra of $S$ over the field $\mathbb F_{2^{\varphi(N)}}$. Indeed $e$ selects just the primitive $N$th roots, and 2 has order $\varphi(N)$ modulo $N$ by $v_3(4^{3^i}-1)=i+1$ (induct by cubing). Thus the primitive roots are a single Frobenius orbit. The kernel of augmentation over $S$ is nilpotent, generated by the two generator differences of orders $J$ and 2. Hence $eR$ is a unit if its sum along $S$ has nonzero primitive component.

The lower term $D(3uj)$ is invariant under $T$ since the corresponding units are 1 modulo $M/3$. Multiplication by $u$ permutes each $S$-fiber. For an odd-part class represented by $y\bmod L$, representatives in its fiber are precisely the odd $j\bmod M$ congruent to $y\bmod L$. Set $\xi=\exp(2\pi i/L)$ and interpret fractions in exponents modulo $L$. The $\zeta^j$ in this fiber are all the roots of $X^{2^{h-1}}+\xi^{y/2}$. Their product is $\xi^{y/2}$ and $\prod(1-\zeta^j)=1+\xi^{y/2}$. Consequently
$$
   \prod_j D(j)=\xi^{-y}\frac{1+\xi^{5y/2}}{1+\xi^{y/2}}
       =\frac{\cos(2\pi(5y/4\bmod L)/L)}{\cos(2\pi(y/4\bmod L)/L)}.
$$
The cosine sign word differs at 1 and $1+L/3$, so has nonzero primitive component. The shift by 4 is invertible and differencing by 5 cannot kill this component since $5\ne\pm1\bmod L$. This proves the unit claim. Multiplying the constant correlation by $e$ now gives (2), since inversion preserves $e$ and sends units to units.

Every row in $e\mathcal D$ annihilates the kernel in (2) under the ordinary coordinate pairing because $e$ is self-adjoint. Hence the row factors through the span of the square classes of the $B_j$. Kummer duality realizes its signs over $K$. For precision one may adjoin square roots of all conjugate factors $1-\zeta^r$ used here and extend the functional to their span. This gives a finite Galois extension over the rationals. Chebotarev supplies a positive density of rational primes with this Frobenius conjugacy class. Choose a place with the desired representative. The primes split in $K$ and reducing a compatible primitive $M'$th root gives $g$. Omit finitely many ramified primes and primes of bad reduction.

## 4. Coefficients, signs and returns

Use the residue condition $P^2g=Q(1+g)^2$ with $\ell\nmid Q$ as in [Local supply](local-supply.md). The probability is $(\ell-1)/\ell^2$ in the box, $1/\ell$ with $P$ fixed and $2/\ell$ with $Q$ fixed after adjoining $\sqrt{|Q|}$, since $g$ and $-1$ are squares. Take disjoint finite batches for each requested row, copy and $a,c$. The sum of probabilities for each request can be made arbitrarily large by partial summation. For a fixed batch CRT gives independence in the limiting box. The failure probability is bounded by the sum over requests of the exponentials of minus their respective sums. This proves density one, also after restriction to eligible pairs of positive proportion. One residue choice per request gives the common congruence families.

For the nonreal subregion $0<Q\le H$, $|P|<2\sqrt Q$ in the signed box of height $H$, each fixed modulus is still equidistributed by Riemann sums in $(P/\sqrt H,Q/H)$. Coprime pairs have positive proportion there. For example use the inner rectangle $0<P<\sqrt H$, $H/2<Q\le H$ and ordinary Möbius inversion, whose floor errors are $O(H\log H)$ against area of order $H^{3/2}$. Torsion forces the rational algebraic integer $P^2/Q-2$ to lie in $\{-2,-1,0,1,2\}$, negligible here.

By [the failure dichotomy](local-words.md) the nonsquare test leaves only $\pm q$ times a square, where $q$ is the largest prime. There are at least two distinct primes in $m$, so a return has rank $n/q^{v_q(n)}>2$ and avoids $PQ\Delta$ at $q$. This is covered for real roots by the written Return theorem. For either root type, include $k+1$ copies of one identical row at distinct primes for each $a,c$. A twisted square requires the Legendre bits of $q$ to agree on those copies. Excluding the finitely many tests and these agreement classes costs at most $(A+1)(B+1)2^{-k}$ in relative prime density by CRT. Choose $k$ accordingly. With a single fixed sequence and these tests the excluded classes still contain infinitely many primes.

## 5. A reproducible concrete progression

Take $h=4,b=2,a=c=0$, $Q=1$. The [checker](check_difference_order.py) constructs 23 distinct primes with $g$ of order 144 and $P=z+z^{-1}$ modulo each prime, $z^2=g$. The [penultimate line of the log](deterministic-checks.txt) gives their simultaneous CRT progression for $P$. The calculation checks the row span contains every pair difference along the order-three orbits, using the multiplier 49. Therefore **every** eligible $P$ on this progression works for all $m$ in §1 with $E_m\ne0$, using the real-root Return draft. For example use any number of primes $\pm2,\pm4\bmod9$, together with 17 and no other exceptional prime, with arbitrary positive exponents and at least two primes in total. One can also take three exceptional primes of weight 1 by (1). No coefficient-density input is needed for this certificate. As a separate check, closing the identity vector under all 24 differences produces 6,847 vectors including zero. Every nonzero one distinguishes two entries in a triple and pairs nontrivially with the row span. The checker also verifies the fiber sign identity in §3 with integer arithmetic for $3\le h\le7$, $2\le b\le5$.

**A nonreal progression without the Return dependency.** The last line gives a second, simultaneous certificate with $P=1,Q=2Z^2$. For each residue $P_0$ in the first construction choose $2Z^2P_0^2=1\bmod\ell$, possible since $\ell\equiv1\bmod8$. This preserves all the ratios. For every $Z$ on this progression and every $m$ above with $E_m\ne0$ whose largest prime is 3 or 5 modulo eight, the same detection proves a witness. These coefficients are eligible since $1/(2Z^2)-2$ is nonintegral. The [odd-index argument](mersenne-pair.md) rules out the only possible index prime. For example use 17 and any nonempty finite set of primes congruent to $11\bmod72$ larger than 17, all to arbitrary positive exponents. The classes $11\bmod72$ are $2\bmod9$ and $3\bmod8$.

The same method in §§3–4 gives a density-one statement **in the parameter $Z$** on this quadratic family, for fixed $h,b,A$ and $c=0$ with that largest-prime condition. Each local request requires $2Z^2=g/(1+g)^2$ modulo its auxiliary prime. Both $g$ and 2 are squares, giving two solutions out of $\ell$ and the same divergent sum. This is a statement about a thin nonreal family that does not follow from density one on the line $P=1$.

**Limit.** A prime $1\bmod M$ already makes $E_m=0$. Simultaneously using any finite list of these moduli leaves the same obstruction by taking a prime 1 modulo their least common multiple. Proving that every fixed sequence supplies suitable *varying* orders, or bypassing the local rows altogether, is essential. A zero vector here gives no evidence of failure of the witness statement.
