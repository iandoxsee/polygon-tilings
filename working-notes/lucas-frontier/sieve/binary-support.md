# A large power of two and any number of odd primes

**Proof draft for independent review.** The key is to read the same cutoff twice. A smaller field forces it to lie on a short list of exact boundaries. At such a boundary one can group all terms into complete blocks. The arithmetic comparison then demands a nonzero parity where every block has even parity.

Take nonzero coprime integers $P,Q$ with $Q\equiv2\pmod4$ and set $U_0=0,\ U_1=1,\ U_{j+2}=PU_{j+1}-QU_j$. A witness at $N$ is a prime away from $P^2-4Q$ first dividing the sequence at this positive index and dividing $U_N$ to odd order. Both discriminant signs are allowed. [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) already covers the real case here.

Write $N=B m$, where $B$ is a power of two and $m$ is odd with at least two distinct prime divisors. Put
$$
 A=\operatorname{rad}(m),\qquad T=\operatorname{rad}(m/A),\qquad G=A/T.
$$
Thus $G$ is the product of the primes occurring exactly once. Use $\operatorname{rad}(1)=1$.

**Claim.** There is a witness under either of these conditions.

* If $m$ is squarefree, require $B\ge16A$.
* Otherwise require $B\ge8A$ and $B\ge2C^2$, where $C$ is the smaller of two powers of two. The first is the least power strictly above $4G/3$. The second is the least power at least
  $$
  8\sum_{p\mid A}2^{v_2(p^2-1)-3}
  $$
  with $p$ running over primes.

In particular $B\ge16A^2$ always suffices. For squareful $m$ the linear condition $B\ge8A$ alone suffices. For example every $2^b3^a5^c$ with $a,c\ge2$ and $b\ge7$ works. The result imposes no upper bound on $P,Q$, the number of odd primes or their multiplicities. It leaves small powers of two open in general.

![For m=225 the cutoff can be moved to a complete block boundary, but the largest divisor requires an odd count.](binary-support.svg)

## 1. Two consequences of a failure

Let $z=\exp(2\pi i/N)$, $K_j=\mathbb Q(\zeta_j+\zeta_j^{-1})$, and
$$
 X=P^2-2Q-Q(z+z^{-1}),\qquad R=(2-z)(2-z^{-1}).
$$
The root ratio has infinite order since $P^2/Q$ is nonintegral. The norm of $X$ is the homogeneous cyclotomic factor, an odd integer. At each odd prime dividing the norm, the reduction of $z+z^{-1}$ is prescribed in the prime field, since the prime misses $Q$. Thus there is exactly one prime ideal dividing $X$ above it, of degree one, by the integral generator theorem. No index prime $p$ can occur. Indeed for odd $p\mid m$ the reduced root ratio would have order $N/p^{v_p(N)}$ divisible by $B>p+1$, though that order divides $p\pm1$. Outside the index the order is $N$ and the valuation is the same in $U_N$. These are the [cyclotomic order arguments](comparison.md#1-isolate-first-appearances). Under failure $X$ therefore has even valuations everywhere.

The negative conjugates of $X$ are exactly the unit positions $1\le j\le k$ for an integer $0\le k<N/2$, by monotonicity of cosine for $Q>0$. For $Q<0$ the prefix is empty. We use two tests on this same $k$.

**Upper test.** For every positive odd $r$ prime to $N$, modulo two,
$$
 \sum_{1\le j\le k,\ (j,N)=1}\left\lfloor\frac{rj}{N}\right\rfloor
 = \sum_{d\mid A} [1/4<\{d r^{-1}/N\}<3/4]. \tag{1}
$$
The braces denote fractional parts and the inverse is taken modulo $N$. Indeed use the [sine unit comparison](binary-prime.md#1-the-sign-tests-at-the-original-conductor) with $E_r(z)=z^{(1-r)/2}(1-z^r)/(1-z)$ against $X/R$. The ratio is one modulo four at two. The only finite bits come from the reference, since all valuations of $X$ are even. Möbius expansion of $\Phi_N(2)$ gives exponents $N/d,N/(2d)$ for $d\mid A$, all at least four. As there, the [inverse formula](seven.md#an-existing-inverse-formula) adds the upper-half bits of $r^{-1}$ at those two moduli, precisely the middle-half bit in (1).

**Lower test.** Put $M=B/2$ for squarefree $m$, and $M=B$ otherwise. For every odd $y$ with $0<y<M/2$ we have
$$
 \#\{1\le j\le k:(j,N)=1,\ j\equiv\pm y\bmod M\}\equiv0\pmod2. \tag{2}
$$
Indeed the relative norm of $X$ to $K_M$ has even valuations and is one modulo four. To see the latter, $X\equiv1+2(z+z^{-1})$ modulo four and the relative trace of $z+z^{-1}$ vanishes. One can first remove one copy of a repeated prime still leaving a multiple of $M$, so all lifts are primitive and their roots sum to zero. Thus reciprocity against every unit of $K_M$ forces orthogonality to every signature. [Full dyadic signatures](two-base.md#matching-every-sign) give (2), since the displayed counts are the signs of the relative norm.

## 2. Moving to an exact boundary

Equation (2) lets us replace the cutoff by a multiple of $AM/2$ **without adding or deleting any unit position**.

Use $x=k+1/2$ and strict inequalities. Each complete block of length $AM$ contributes $2\varphi(A)$ positions to each row in (2), an even count. Translation by $AM$ and reflection $j\mapsto AM-j$ preserve the unit filter and the row. Thus it suffices to treat $0<x<AM/2$. The endpoints $0,AM/2$ are even integers, so reflection causes no endpoint ambiguity.

For fixed odd $y$ as above, count the integers $i$ with $|y+iM|<x$ and $(y+iM,A)=1$. The allowed offsets before the coprimality condition form an initial segment of
$$
 0,-1,1,-2,2,\ldots
$$
of length $L(y)\le A$. As $y$ runs through the $M/4$ odd positions, there are at most two consecutive intervals of constant length, whose lengths in offsets differ by one if both occur. Indeed writing $x=hM+r$, $0\le r<M$, the length is $2h+[y<r]+[y>M-r]$.

One interval contains at least $A$ consecutive odd positions since $M\ge8A$. On it, $y$ visits every residue modulo the odd number $A$. Consequently the sum of $L$ consecutive translates of $u(v)=[(v,A)=1]$, with translate step $M$, vanishes identically modulo two. Subtracting its translate by $M$ shows $LM$ is a period of $u$. Its least positive period is $A$. Indeed if $p\mid A$ does not divide a proposed period $d$, take $v\equiv0\bmod p$ and $v\equiv1-d$ at every other prime of $A$. Then $u(v)=0$, $u(v+d)=1$. Hence $L=0$ or $A$.

In the first case every row has at most one offset, so (2) leaves the prefix empty of units. In the second case each row misses at most one offset from the $A$ available at $AM/2$. Exactly $\varphi(A)$ of the $A$ offsets give units and this is even, so (2) permits no missing unit. This proves the assertion, a special case of the [periodic filter idea](periodic-words.md).

## 3. Squarefree odd part

Now $AM/2=N/4$. Thus the negative signs are empty, full or the quarter $j<N/4$. Take the relative norm of $X$ to $K_B$. Use $w=z^m$ and $v=w^{1/m}$, where the inverse is taken modulo $B$. The trace of $z+z^{-1}$ is $\mu(m)(v+v^{-1})$, by summing the primitive lifts using the Chinese remainder theorem. The norm is therefore congruent to $(2-v)(2-v^{-1})$ modulo four, since $\mu(m)=\pm1$. Pair with $E_s(v)$ for $s=1+B/2$. The same reference argument as in (1) gives bit one since $s^{-1}=s$ modulo $B$ lies in the middle half.

The actual bit is zero for empty or full signs since the relative degree $\varphi(m)$ is even. For the quarter let $C_B(y)$ mark residues at distance less than $B/4$ from zero modulo $B$. The sign of the relative norm at the embedding $v\mapsto v^j$ has bit
$$
 Y(j)=\sum_{d\mid m}C_B(dj)\pmod2 .
$$
Indeed count $i<N/4$ with $i\equiv\pm mj\bmod B$, removing multiples of primes of $m$ by inclusion-exclusion. For a divisor $h$ of $m$ write $i=hu$, $d=m/h$. Then $u<dB/4$ and $u\equiv\pm dj\bmod B$. Complete periods contribute twice and the remaining quarter or three quarters contributes $C_B(dj)$ modulo two.

Every summand reverses under $j\mapsto B/2-j$, so $Y$ is invariant. The signature of $E_s$ on the same pair sums to one by the [paired-floor identity](binary-prime.md#3-when-p-is-not-1-modulo-b). Hence the real bit is $\sum_{0<j<B/4,\ j\ {\rm odd}}Y(j)$. Replace each $C_B$ by its complement, harmless since the divisor count is even. For each $d$ the resulting inner sum is the sign bit of the conjugate by $d$ of
$$
 \prod_{0<j<B/4,\ j\ {\rm odd}} 2\cos(2\pi j/B)=\sqrt2 .
$$
Squaring the product gives $\Phi_{B/2}(-1)=2$. The sign bit is additive on multiplication of odd residues, and each prime of $m$ occurs in an even number of divisors since $m$ has at least two primes. Thus the total bit is zero, a contradiction.

## 4. A repeated odd prime

Here the cutoff may be taken at a multiple of $BA/2$ by §2. Choose $T'=T$ for the first choice of $C$ and $T'=1$ for the second. Set
$$
 D=C T',\quad H=N/D,\quad r=1+\ell H
$$
with $\ell$ positive odd. Since $T'\mid m/A$ and $B\ge2C^2$, the length $H$ is a multiple of $2CA$. In particular $D\mid H$, so $r^{-1}=1-\ell H$ modulo $N$. Also $BA/2$ is a multiple of $2CA$ since $B\ge4C$.

The left side of (1) is zero. Indeed
$$
 \left\lfloor\frac{rj}{N}\right\rfloor
 =\left\lfloor\frac{\ell j+\lfloor j/H\rfloor}{D}\right\rfloor .
$$
On every interval between consecutive multiples of $2CA$ the offset $\lfloor j/H\rfloor$ is fixed. The endpoints are not units. Pairing unit positions $CA$ apart changes the floor by the odd integer $\ell A/T'$. The number of pairs per interval is $C\varphi(A)/2$, even.

**First choice.** Use $\ell=1$. Now $3/8\le A/D=G/C<3/4$. For $d=A$ the distance calculation uses $A/D-A/N$, strictly between $1/4$ and $3/4$ since $A/N\le1/B$. For every proper divisor $d\mid A$ we have $d/D\le A/(3D)<1/4$. Thus precisely the largest divisor contributes on the right side of (1). This proves the first bound.

**Second choice.** Now $D=C$ is a power of two at least 16. For odd $\ell$ and $d\mid A$, the perturbation $d/N$ is at most $1/B<1/C$, so membership in the middle half is unchanged. On odd residue classes modulo $C$ up to sign put
$$
 W(x)=[1/4<\{x/C\}<3/4],\qquad T_p f(x)=f(px).
$$
It suffices to show that $\prod_{p\mid A}(1+T_p)W$ is nonzero, as this is the right side of (1) as a function of $\ell$.

The group of odd residues up to sign is cyclic of order $L=C/4$ with generator 5. Indeed $v_2(5^j-1)=2+v_2(j)$ for $j\ge1$ by repeated squaring. Identify functions with polynomials $\sum_{i=0}^{L-1} f(5^i)X^i$ modulo $X^L-1=(X+1)^L$ over the binary field. Translation by $5^j$ multiplies by $X^{-j}$. Since $5^{L/2}=1+C/2$ modulo $C$, translation by this element reverses $W$. Thus
$$
 (1+X^{L/2})W=1+X+\cdots+X^{L-1}=(X+1)^{L-1}.
$$
So the multiplicity at $X=1$ of $W$ is $L/2-1$. For each $p\mid A$, set $s_p=2^{v_2(p^2-1)-3}$. Our choice gives $\sum s_p\le L/2$. Writing $\pm p\equiv5^j\bmod C$ with sign chosen to give 1 modulo four, we have $2^{v_2(j)}=s_p$ since $v_2(\pm p-1)=v_2(p^2-1)-1< v_2(C)$. Hence $1+X^{-j}$ adds exactly $s_p$ to the multiplicity. The total is at most $L-1$, proving nonvanishing and finishing the proof.

## Checks and limits

Run [audit_binary_support.py](audit_binary_support.py) with Python 3 for independent checks of the residue counts, block tests and small instances. The proof relies on the indicated comparison and signature results. No computation is needed as a premise. There is no end-to-end Lean proof or priority claim. The restriction on the power of two still leaves infinitely many indices in [Granville's question, §7](https://arxiv.org/abs/1212.6306).

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments and checks.
