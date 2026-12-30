# The neighbours of four times a prime

**Computer-assisted proof draft for independent review.** Take coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$. Put $U_0=0$, $U_1=1$ and $U_{i+2}=PU_{i+1}-QU_i$. Suppose $p\ge5$ and $q=4p+e$ are primes, $e\in\{1,-1\}$. Assume either that a power of two equals $-1$ modulo the odd part of $p-1$ (allow modulus one), or that $p\ge7$ and $(p-1)/t_p\ge64$ for the [signature period](sparse-steps.md#2-the-period-from-a-single-prime).

**Claim.** At every $2^c p^a q^b$ with $a,b\ge1$, $c\ge0$, a prime outside $P^2-4Q$ first divides the sequence and occurs with odd valuation. There is no size or signature condition at $q$ besides the stated relation.

The [two-block argument](single-block.md) stops when $q\equiv\pm1\bmod p$. Here the coincidence makes $1/p$ equal to $\pm4$ at $q$. We test 27 rational multipliers. Their entire calculation depends on residues and which thirtieths of the circle contain two endpoints. The few possibilities left lie close to zero or the midpoint. In each, a factor of two between lengths conflicts with the factor of four between steps.

![The surviving cells lie near the two ends of the range of L.](fourfold.svg)

## 1. Two lengths at the larger prime

Use [the preliminary cases](comparable.md#1-two-consequences-of-a-missing-witness) for real roots and for $a=b=1$, $c\le2$. Otherwise assume failure. The only possible old prime of odd valuation is $q$. If present the cyclotomic factor is $\pm q$ times a square. Yet $q\equiv3,5\bmod8$ and the factor is $1\bmod8$. Indeed write the factor as $\Phi_{pq}(\alpha^s,\pm\beta^s)$ for the characteristic roots, with $s=2^{\max(c-1,0)}p^{a-1}q^{b-1}\ge3$. At two there is an odd and an even root, so only the even power of the odd root survives, as in [the mod-eight calculation](squareful.md#6-the-remaining-prime).

Use the [two projections](cubic-collision.md#1-two-projections-and-a-common-cutoff), specifically (2) at $p$ and the lower sine tests at $q$, without any orbit hypothesis at $q$. There is a cutoff $0\le K\le H=(pq-1)/2$. Write
$$
 K=Jq+r=Lp+t,\quad 0\le r<q,\quad 0\le t<p,\qquad
 h=(q-1)/2,\quad D=\min(r,q-1-r).
$$
At $p$ we have $t=J$ or $p-1-J$. At $q$, with $f_d$ the indicator of the first $d$ opposite pairs, the word
$$
  F(x)=f_D(x)+f_L(4x)
$$
is orthogonal modulo two to all sine signatures and their translates. The argument [for twice a prime](twice-neighbors.md#1-projections) applies without change if either length is 0 or $h$. The other must then be an endpoint by the dyadic prefix theorem, since the first contributes a constant to the translated middle-third sums. They must be equal by an odd-weight sine signature, giving $K=0,H$.

Assume now $0<D,L<h$. Put $i=L-4J$. Since $r=ip+t-eJ$, the possibilities are as follows. The last column gives $(i,A,B,C)$ with $D=Ap+BJ+C$.

| $e$ | $t$ | Rows |
|---|---|---|
| $1$ | $J$ | $(1,1,0,0),(3,1,0,0)$ |
| $1$ | $p-1-J$ | $(0,1,-2,-1),(1,2,-2,-1),(2,1,2,1),(3,0,2,1)$ |
| $-1$ | $J$ | $(0,0,2,0),(1,1,2,0),(2,2,-2,-2),(3,1,-2,-2)$ |
| $-1$ | $p-1-J$ | $(0,1,0,-1),(2,1,0,-1)$ |

## 2. A finite calculation for unbounded primes

For a unit ratio $a/b$ modulo $q$, let $u$ be an odd lift and put
$$
 S_X(a/b)=\sum_{j=1}^X\lfloor uj/q\rfloor\bmod2.
$$
The bit $s_u(j)=\lfloor uj/q\rfloor\bmod2$ is unchanged on opposite pairs. The identity $s_u(vj)=s_{uv}(j)+s_v(j)$ for odd lifts gives the required equality
$$
 S_D(a/b)=S_L(a/(4b))+S_L(1/4). \tag{1}
$$

**Why finitely many inputs suffice for each test.** Take positive $a,b$ prime to $q$. Choose $z$ modulo $2b$ by $zq\equiv b-a\bmod 2b$. With $u=(a+zq)/b$, on the block $\lfloor aj/q\rfloor=m$ the summand is exactly
$$
 \left\lfloor\frac{zj+m}{b}\right\rfloor\bmod2.
$$
Its period divides $2b$. A full period of length $2b$ has parity $bz$ by pairing $j$ with $j+b$. Thus $4b$ terms always cancel and $2b$ suffice when $b$ or $z$ is even. The block endpoints are $\lfloor m q/a\rfloor$ and $\lfloor(m+1)q/a\rfloor$, with the lower excluded and upper included, truncated at $X<q$. This convention is valid since $(a,q)=1$.

Take $N=30$ and all 27 ordered pairs $a,b>0$ with $ab\mid N$. For $q>150$, the two sides of (1) need only
$$
 q\bmod 8N,\quad D\bmod 2N,\quad L\bmod 8N,\quad
 d=\lfloor ND/q\rfloor,\qquad \ell=\lfloor NL/q\rfloor .
$$
Indeed $d,\ell$ determine the last block for each numerator since $a\mid N$. On the left $2b$ divides $2N$ and the only case needing $4b$ is $b,z$ odd, when $a$ is even and $4b\mid2N$. On the right the denominator $4b$ is even, so $8b\mid8N$ terms cancel. Changing $q$ by $8N$ preserves $z$ and shifts every complete endpoint by a multiple of the respective cancellation length, since $ab\mid N$.

Here is the full enumeration in [audit_fourfold.py](audit_fourfold.py). Run with Python 3.10 or later, without optimization.

1. For $q\le150$ directly toggle the pairs of units up to $K$, retain interior cutoffs passing $\min(t,p-1-t)=J$, and test all odd lifts. All 351 cutoffs over six pairs fail.
2. For larger $q$ take every $p,J\bmod 2N$ with $p(4p+e)$ coprime to $2N$, and the six rows for the chosen sign. These fix the three required residues. For each $0\le\ell<15$ bound $d$ by
$$
 \frac{ND}q=\frac{AN+B(\ell+\eta)+(4C-Ae-Bi)N/q}{4},\qquad
 0\le\eta<1 .
$$
Here $|4C-Ae-Bi|\le5$. Replace the last numerator term by the interval from zero to its sign. Round both resulting bounds down and include every integer between them in $[0,14]$. This can retain extra cells.
3. Evaluate (1) in each cell. The script uses $q_0=4(16N^2+p_0)+e$ for the chosen residue $p_0$, and picks lengths in the prescribed cells with the prescribed residues. Each cell is wider than $8N$. Primality of $q_0$ is unnecessary by the block calculation.

| $e$ | Cells tested with multiplicities | Low | High | All other survivors |
|---|---:|---:|---:|---:|
| $1$ | 52,560 | 21 | 16 | 0 |
| $-1$ | 50,040 | 20 | 16 | 0 |

Low means $A=0,B=2,\ell\le5,d\le3$. High means $A=1,B=2,\ell\ge12,d\ge13$. Thus the enumeration covers every prime pair in the claim. A second, optional direct check through $q=1000$ is included as a regression test.

## 3. Distinguishing steps from lengths

Let $B_3(y)$ be the bit that $y\bmod q$ lies strictly between $q/3$ and $2q/3$. It is the signature of multiplier three. For $j<q/3$ the bit $B_3(j/2^v)$, $v\ge1$, is the middle-third bit of $zj\bmod 2^v$ with $zq\equiv-1\bmod2^v$, by [the lower-third calculation](dyadic.md#lower-third). Here $z$ is odd. Every complete period has odd weight by reflection about zero, and the bit at zero is zero.

**Low.** Both lengths are below $q/3$. The rows give $L=2D$ with $D$ even or $L=2D+1$ with $D$ odd. Let $t$ be the valuation at two of the even member of $D,D+1$. Then the even member of $L,L+1$ has valuation $t+1$. Test $F$ against $B_3(4x/2^{t+1})$. On the second interval the sum becomes
$$
 \sum_{j\le L} B_3(j/2^{t+1})=1
$$
by an odd number of complete periods, appending a zero bit if necessary. On the first interval the denominator reduces to $2^{t-1}$. If $t=1$ all bits are zero. Otherwise the same count through $D$ gives an even number of periods. This contradicts orthogonality.

**High.** Put $R=h-D$. In both rows $R=p-1-2J$ is positive and even, and $h-L=2R$. Since $L\ge2q/5$, we have $4R<q/3$. Complement both intervals, preserving $F$, then double both lists. A tail of length $R$ becomes the odd positions through $2R-1$ up to sign. The other tail similarly gives the odds through $4R-1$ with the original relative factor $1/4$.

Write $t=v_2(R)\ge1$. Test at the same scale as before but with denominator $2^{t+3}$ on the second list, i.e. use $B_3(8x/2^{t+3})$ on the original word. The first list sees denominator $2^{t+1}$. Its $R$ odds fill complete odd residue systems, each of even weight since reflection has no fixed odd residue. The second list sees denominator $2^{t+3}$. Its $2R$ odds split into an odd number of blocks of $2^{t+1}$ odds starting at 1. Each block represents every odd class up to sign once, also after multiplication by the odd $z$. With $d_0=2^{t+3}$, the number selected per block is the number of odds between $d_0/3$ and $d_0/2$. This is $d_0/4$ minus the nearest integer to $d_0/6$, odd because $d_0/4$ is even and the nearest integer is $(d_0/2\pm1)/3$, odd. Again the two parities disagree.

Only $K=0,H$ remain. [The endpoint arguments](comparable.md#2-three-multipliers) now apply since there is no odd old valuation. This finishes the reduction to the linked drafts.

### Reuse with a general even step

For $k=2^a w$ with $w$ odd, replace $4x$ by $2kx$ in $F$. The same proof excludes both of these configurations.

* $L=kD$ for even $D$ or $L=k(D+1)-1$ for odd $D$, with $0<D,L<q/3$. Test $B_3(2kx/2^{t+a})$, where $t$ is the valuation at two of the even member of $D,D+1$. The second list contributes one as before. The first now uses $wj/2^{t-1}$ with $wj\le kD\le L<q/3$, so the same period proof applies.
* $h-L=kR$ with $R=h-D$ positive even and $2kR<q/3$. With $t=v_2(R)$ test $B_3(4kx/2^{t+a+2})$. After doubling both tails the first list sees $wj/2^{t+1}$ with $wj<2kR$, and the second sees $j/2^{t+a+2}$. The same reflection and odd block counts apply.

These are purely combinatorial exclusions under the translated signature tests. They do not imply that the two configurations exhaust the surviving cells for another $k$.

**Scope.** The finite residue calculation adapts to fixed steps other than four by changing the denominator and periods in (1). The remaining cells and the possible old valuation require separate arguments. This proof does not treat general $q=2kp\pm1$ or remove the hypothesis at $p$. It has no end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
