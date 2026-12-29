# Reading the ends of a prefix from independent sign changes

**Proof draft for independent review.** Let $P,Q$ be nonzero coprime integers with $Q\equiv2\bmod4$ and $\Delta=P^2-4Q<0$. In $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-QU_j$, a witness is a prime outside $\Delta$ first dividing the sequence there with odd valuation.

Let $n=N$ or $2N$ with $N$ odd, **not squarefree**, and with at least two distinct prime factors. Write
$$
 m=\operatorname{rad}N=Mq,\qquad q=\max\{p:p\mid N,\ p\text{ prime}\},\qquad r=\omega(M).
$$
Assume a power of two is $-1$ modulo the odd part of $q-1$, with modulus 1 allowed. Assume also that **at least one prime dividing $m$ is 3 modulo 4**.

The [quadratic extension](sign-extension.md) removes this last restriction in parts 1 and 2. We state the consequences under failure.

1. The homogeneous cyclotomic factor $C_n=\Phi_n(\alpha,\beta)$, where $\alpha,\beta$ are the characteristic roots, is a positive square. **No prime can return to odd valuation in this factor.**
2. If $q>M$, the sign cutoff $k$ of [the arithmetic comparison](compression.md) satisfies
$$
 k\equiv 0,-1,(m-1)/2\pmod m. \tag{1}
$$
3. The same conclusion holds without $q>M$ if every prime dividing $M$ is 3 modulo 4, a **common** power of two is $-1$ modulo the odd parts of all $p-1$ for $p\mid m$, and
$$
 q>1024\cdot9^r. \tag{2}
$$

Thus by [the signed-square exclusion](squareful.md) all indices here in which every odd prime is repeated have a witness, even without the size assumptions in 2 and 3. By [the two-prime comparison, §§4–5](mixed_rigidity.md#4-testing-a-repeated-prime), so do all the two-prime cases with $q\ge7$. At $q=5$ use [the small-prime draft](deep-digits.md). For general mixed indices the [inverse-slope bounds](reflection-bound.md) supply this last step when $q>M$, as explained in [the combined result](sign-extension.md). Real roots with these coefficients are already covered above 30 by [Granville, Theorem 3](https://arxiv.org/abs/1212.6306).

The main idea is to count the changes of an interval as one prime coordinate varies. When $q>M$, the changes are all separated on each side of the interval. Even when they overlap, independent changes of sign in the other coordinates make most coincidences rare.

![Two lists of endpoints and the change they force.](sign-fibers.svg)

## 1. Projecting a self-pairing

Write $K_v=\mathbb Q(\zeta_v+\zeta_v^{-1})$, $\xi_v=\zeta_v+\zeta_v^{-1}$. Put
$$
 B=\operatorname{Norm}_{K_N/K_m}(P^2-2Q\mp Q\xi_N)
$$
with minus at $N$, plus at $2N$. Its reduction modulo four is 1 since the trace vanishes on removing one repeated prime. The signs at $N$ form a prefix through $k<N/2$ up to complementation. At $m$ their relative sums on opposite unit classes give the prefix through
$$
 K=\min(k\bmod m,m-1-(k\bmod m)),
$$
again up to complementation. Complete periods contribute zero and reflection gives the displayed fold. Write $Y$ for this prefix indicator on $G=(\mathbb Z/m)^\times/\{\pm1\}$, with the constant removed.

By [the order argument](compression.md#arithmetic-inputs), all odd valuations are even except possibly at one degree-one place over $q$. Write $E$ for its parity, zero when absent. For every $h\equiv1\bmod M$ prime to $q$, the automorphism $\sigma_h$ fixes this place by inertia. Thus $D=\sigma_h B/B$ has even valuations and is 1 modulo four at two. Pair it with every conjugate by quadratic Hilbert reciprocity. As in [the self-pairing proof](self-pairing.md#1-zero-autocorrelation), the finite symbols are trivial, so
$$
 vv^*=0\quad\text{in }\mathbb F_2[G],\qquad v(x)=Y(hx)+Y(x),
$$
where star inverts group elements. If $E=0$ we may instead use $B$ itself, retaining the possible constant in its signs.

Here is the projection we need. The group on the $q$ coordinate up to sign is cyclic. If $q\equiv3\bmod4$, push $v$ down to this group by summing on fibers. It is of odd order and the image is zero: at any character inversion is a Frobenius power, so the product equation forces every character value to vanish.

Otherwise retain a prime $p\mid M$ with $p\equiv3\bmod4$. Project first to $G_{pq}$ and then kill the odd part of the $p$ coordinate. The resulting group is isomorphic to $(\mathbb Z/q)^\times$, since the $p$ coordinate has just its two signs left and we divide by simultaneous negation. On a cyclic group of order $2^b e$ with odd $e$ and $b\ge1$, the polynomial of the projected vector times its inverse-variable polynomial vanishes modulo $(T^e-1)^{2^b}$. At each $e$th root the two multiplicities agree by the Frobenius assumption, hence each is at least $2^{b-1}$. Thus this vector projects to zero on quotienting by the involution, as in [the quarter-turn proof](quarter-turn.md#1-a-pairing-at-conductor-q).

Consequently the sums of $Y$ on the fibers over $G_q$ are constant, since all changes $h$ in the $q$ coordinate are available. That constant is $E$. Indeed pairing $B$ against $E_u(\zeta_q)$ gives the Legendre bit of $u$ times $E$ at finite places. The full sum of the unit's signs downstairs equals this same Legendre bit by Eisenstein's lemma. Choose $u$ a nonsquare. Complementing $Y$ does not affect the projection because the fibers have even size $\varphi(M)$.

Under the common-power hypotheses in 3 we may retain **all odd components** of the other coordinates. In fact
$$
 G\simeq A\times (\mathbb Z/q)^\times\times C_2^{r-1},
$$
where $A$ is the product of the odd parts at primes of $M$. Kill only $C_2^{r-1}$ and then quotient by the sign at $q$. The preceding polynomial argument works after evaluation at each character of $A$, since a common Frobenius power simultaneously inverts its values and the odd-order roots on the cyclic factor. For odd $q$ with $q\equiv3\bmod4$ the cyclic factor before the last quotient still has even order. Thus when $E=0$ the signs of $B$ sum to zero on each orbit of independent sign changes at primes of $M$. Complementation is immaterial because these orbits have size $2^r$.

## 2. Two lists of endpoints

Use coordinates $j=Mx+qd\bmod m$, with $x\bmod q$ and $d\bmod M$. Put $U=(\mathbb Z/M)^\times$. By §1,
$$
 \sum_{d\in U} [\,|Mx+qd|_m\le K\,]=E\pmod2
 \qquad (x\ne0),\tag{3}
$$
where the subscript denotes least absolute residue in magnitude. At zero the sum is even by pairing $d,-d$. For a fixed $d$ the jumps between $x$ and $x+1$ occur at
$$
 a_d=\left\lfloor\frac{K-qd}M\right\rfloor,\qquad
 b_d=\left\lfloor\frac{-K-1-qd}M\right\rfloor\pmod q.
$$
Coincident jumps count twice, including for an empty or full interval. This follows by counting integer points in the interval with right endpoint included and the second displayed boundary excluded, then reducing modulo $q$. When $q>M$ each of the two lists is injective. Indeed for distinct $d,e\bmod M$ we have $|q(d-e)|_m\ge q>M$. A match $a_d=b_e$ requires
$$
 |2K+1-q(d-e)|_m<M.\tag{4}
$$

### A return is impossible

If $E=1$, then $C_n=\epsilon q z^2$, $\epsilon=\pm1$. It is 1 modulo eight. Indeed $s=N/m\ge3$ is odd, the homogeneous factor is $\Phi_m(\alpha^s,\pm\beta^s)$ in the two cases, and the roots at two lift separately to an odd and an even root. The latter to power $s$ vanishes modulo eight and the former occurs to even degree. Thus $q\equiv\epsilon\bmod8$.

Also $M\mid q-\epsilon$. To recall [the return argument](return-support.md#1-a-return-fixes-the-residue), at every prime $\ell\mid-\Delta$ the factor is a nonzero square by coincident roots and $\Phi_n(1)=1$. Thus $(\ell/q)=(\epsilon q/\ell)=1$ by reciprocity. Since $-\Delta$ is odd this gives $(\Delta/q)=(-1/q)=\epsilon$. The order of the reduced root ratio is $n/q^{v_q(n)}$ and divides $q-\epsilon$, as required. In particular $q\ge 8M-1$.

Equation (3) now requires constant one, which is impossible. Put $y=Mx\bmod q$, $1\le y<q$. The sum counts integers $j=y+tq$ in $[-K,K]$ prime to $M$. As $y$ varies the allowed range of $t$ before the coprimality filter is fixed on at most three consecutive intervals, since each of its endpoints changes at most once. One interval therefore contains $M$ consecutive values of $y$. Each fixed $t$ contributes $\varphi(M)$ positions in that block, even. Constant one would give the odd total $M$ modulo two, a contradiction.

This leaves $E=0$, so $C_n$ is a square up to sign, necessarily positive by the same reduction modulo eight.

### Separated endpoints

Now suppose $q>M$. The two lists coincide exactly. If $M$ is prime, use [the two-interval argument, §§1 and 3](mixed_rigidity.md#3-only-three-cutoffs-remain) with $p=M$ and with the projected word known to vanish by (3). In brief it says the intervals of lengths $D=\min(K\bmod q,q-1-(K\bmod q))$ and $L=\lfloor K/M\rfloor$ on opposite classes modulo $q$, of steps $1,M$ respectively, coincide. Then $D=L$, and comparing squares forces $M^2=1\bmod q$ unless $D=0$ or $(q-1)/2$. These two endpoints give $K=0$ or $(m-1)/2$ respectively.

For composite $M$ there is a permutation $d\mapsto e$ of $U$ matching the lists. The differences $d-e$ lie in at most two adjacent classes by (4). If neither is zero, pick distinct primes dividing $M$, one not dividing the first difference and the other not dividing the second. This is possible since consecutive integers have no common prime factor, and for a single difference only one prime is needed. Choose $d$ congruent to the designated differences at those primes and 1 at the others. Then $e$ cannot be a unit. If zero is allowed, the only possible nonzero step is $1$ or $-1$, and summing all the differences gives zero modulo $M$. Fewer than $M$ terms occur, so every difference is zero.

Consequently $a_d=b_d$ for each $d$. Every summand in (3) is individually constant on the whole $q$-axis. By (4) we have either $2K+1<M$ or $m-2K-1<M$. In the first case each interval is too short to contain a complete fiber, and in the second its complement is too short to do so. Thus the prefix is empty or full, yielding (1).

## 3. Endpoints that can overlap

Under the hypotheses of 3 the analogue of (3) has zero right side for **each orbit** of $d$ under independent sign changes at primes of $M$. At $x=0$ it still holds by negation. Thus every $a_d$ must match another endpoint in the same orbit.

For a uniformly chosen $d\in U$ consider a possible partner $e=d-t$ in that orbit. Put $R=M/\gcd(M,t)$. At each prime dividing $R$ the condition is $2d=t$ modulo that prime. Elsewhere it is automatic. Thus the probability for this shift is exactly $1/\varphi(R)$.

An $a$ to $a$ match needs $t\ne0$ and $|qt|_m<M$. An $a$ to $b$ match needs (4). Each allowed range of $t$ is therefore an open circular interval of length $2M/q$. In each such interval there is at most one $t$ with $R<\sqrt{q/2}$. Indeed distinct fractions $t/M$ with denominators $R_1,R_2$ have circular separation at least $1/(R_1R_2)$. In the first range the small candidate is already zero and disallowed. In the second range any nonzero small candidate has probability at most $1/2$.

For each $R\ge\sqrt{q/2}$ there are at most $2R/q+1$ possible shifts per interval. Since $R/\varphi(R)\le(3/2)^r$ and $M$ has $2^r$ divisors, the probability of a match in either list via a **nonzero** shift is at most
$$
 1/2 + 2\cdot3^r(2/q+\sqrt{2/q}) <1
$$
under (2). Hence the zero shift in (4) must be possible. This gives a short interval at one end, as in §2.

For clarity, zero shifts at some positions alone need not exclude a short interval. If $K>0$ is in the lower range, use the set of signed integers $|j|\le L=K$ prime to $m$. In the upper range take the complement and multiply by two. This gives instead the signed **odd** integers $|j|\le L=m-2K-2$ prime to $m$, provided $K<(m-1)/2$. Indeed the first omitted positive position is $K+1$, at doubled distance $m-2K-2$ from $m$. The orbit parity is unchanged since an orbit has even size and doubling permutes the orbits. In either nontrivial case $1\le L<M$.

Every selected $j$ has to be paired with a distinct selected $j'$ congruent to $j$ modulo $q$ and independently equal to $\pm j$ at all primes of $M$. Thus $j-j'=tq$ with $0<|t|\le2L/q$. For $2L<q$ this is impossible. Otherwise count the possible positive $j$. At primes of $R=M/\gcd(M,t)$ one needs $2j=tq$, so at most $L/R+1$ positions qualify. For each $R$ there are at most $4LR/(Mq)$ possible nonzero $t$, since $M/R$ divides $t$. Summing the $L/R$ part over the divisors, and counting the extra one over all $t$, gives the upper bound
$$
 4L^2 2^r/(Mq)+4L/q\le 4L(2^r+1)/q .
$$
But even the number of positive positions coprime to $2m$ is at least $L(2/3)^{r+1}/2-2^{r+2}$ by inclusion-exclusion. This is larger than the bound by (2) and $L\ge q/2$. This contradiction proves (1).

The [sample checks](audit_sign_fibers.py) illustrate endpoint counting and test the short-interval conclusion. They are independent of the proof. The arithmetic input relies on the linked drafts, and this argument has no end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks. No claim of priority is made.
