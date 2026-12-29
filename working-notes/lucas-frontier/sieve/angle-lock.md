# A necessary angle condition with an arbitrary cofactor

**Proof draft for independent review.** Let $P,Q$ be coprime nonzero integers. Suppose the ratio of the roots of $X^2-PX+Q$ has infinite order. Use $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$. A witness is a prime outside $P^2-4Q$ which first divides $U$ at the given index and does so to odd order.

The guiding question is how much of the angle of a complex root we can recover from quadratic characters. At a prime $q$ we see a binary vector with about $q/2$ entries. With many other primes in the index one might expect to need many unrelated intervals. In fact **one periodic filter and two moving ends suffice**. The filter may delete many entries, but it leaves enough information to recover the angle to within $O(1/q)$ after scaling.

## Statement

Take $N=n/2$ if $n\equiv2\pmod4$, otherwise $N=n$. Let $q$ be its largest prime, odd, and put
$$
 h=N/q^{v_q(N)},\quad a=\operatorname{rad}(h),\quad D=N/(aq).
$$
The radical includes 2 when present, and $\operatorname{rad}(1)=1$. Let $\delta$ be the codimension of the space of signs at $q$ defined in §1. Write $K=\delta+1$, $T=K(K+1)/2$. Assume
$$
 q>12a,\qquad (\delta=0\quad\text{or}\quad q>48aKT). \tag{1}
$$
Equivalently, require $q>12a$ at full rank, and $q>48aKT$ otherwise. Only in the class $Q\equiv2\pmod4$ require that $N$ have a repeated prime. The [squarefree draft](squarefree-complete.md) treats the excluded complex-root indices above 30 separately.

**Proposed theorem.** For complex roots, set $\theta=\arccos(|P|/(2\sqrt Q))$. If there is no witness then, with distance to the nearest integer denoted by double bars,
$$
 \begin{array}{ll}
 \|2D\theta/\pi\|\le8/q & (PQ\text{ even}),\\
 \|6D\theta/\pi\|\le24/q & (PQ\text{ odd}).
 \end{array} \tag{2}
$$

There is no bound on the number of other prime factors or the exponents. The restrictions on $q$ matter. For fixed coefficients and fixed $D$, the left side is a fixed positive number by nontorsion. For squarefree $n$ we have $D=1$. Thus a sufficiently large $q$ satisfying (1) gives a witness in **every complex-root coefficient class** for fixed coefficients, using the separate squarefree result when needed. Varying $D$ may move the left side close to zero. We do not have a uniform estimate on $\delta$.

**Additional conclusion.** For $Q\equiv2\pmod4$, $N$ odd with $a>1$ and $q^2\mid N$, condition (1) alone gives a witness for complex roots. This includes a returning prime and allows any multiplicities among the other primes.

**Example.** At $N=3\cdot5\cdot193$, $q=193$, $a=15$, $D=1$ and $\delta=0$. For $(P,Q)=(2,5)$, $\pi/4<\theta<\pi/2-\pi/12$ by the cosine values. Thus $\|2\theta/\pi\|>1/6$. For $(1,3)$, $3\pi/8<\theta<5\pi/12$, so $\|6\theta/\pi\|>1/4$. Each sequence has a witness at both $N$ and $2N$ under this draft.

![Residue counts come from consecutive translates of one periodic word.](angle-lock.svg)

## Shared indices for real and complex roots

Here are two consequences of combining the additional conclusion with the [return theorem](return-rank.md) and the [squarefree draft](squarefree-complete.md). The prime supplying a witness may depend on both the sequence and the exponent.

| Indices, all $e\ge1$ | Real example $(P,Q)$ | Complex family | $\dim C_q$ | $\delta$ |
|---|---|---|---|---|
| $15\cdot181^e$ | $(6,5)$ | All $Q\equiv2\pmod4$ with $P^2<4Q$ | 90 of 90 | 0 |
| $3\cdot2689^e$ | $(392,391)$ | Same | 1342 of 1344 | 2 |

Keep coprimality and nonzero coefficients. One can take any real-root pair congruent to the example modulo the indicated prime. Indeed the roots reduce to $1,r$ with $r=5,391$ of order 15 and 3 respectively. For the complex family exponent one uses the squarefree argument, and the remaining exponents use §4. In the second row $K=3,T=6$, and $48aKT=2592<2689$. Thus some actual rank loss is allowed. These examples illustrate a general rule for odd squarefree $h>1$ and $q$ satisfying (1) with $a=h$ whenever $q$ first occurs at $h$ in the real sequence.

## 1. What is being measured?

Take $P>0$ by alternating signs. On $G=\mathbb F_q^\times/\{\pm1\}$ take the binary span $C_q$ of
$$
 S_r(x)=\lfloor rx/q\rfloor+\lfloor x/q\rfloor\pmod2
$$
for all odd positive $r$ prime to $q$. It is closed under translations since $S_r(ux)=S_{ru}(x)+S_u(x)$ for odd $u$. Its codimension is $\delta$. The all-ones vector has inner product $\lambda_q(r)=[(r/q)=-1]$ with $S_r$ by Gauss's lemma. In particular the all-ones vector is not in the orthogonal complement.

For $t\ge0$ let
$$
 B_t(y)=\#\{j\in\mathbb Z: |j|\le t,\ (j,a)=1,\ j\equiv y\pmod q\}\pmod2\qquad(y\ne0).
$$
This is even in $y$. It counts the positive positions in both opposite classes. Put $\rho=\theta/\pi$ for $n=N$ and $\rho=1/2-\theta/\pi$ otherwise. For real roots take $\rho=0$.

**Comparison.** Failure implies, for one bit $E$,
$$
 Y=B_{N\rho}+B_{N\rho_0}+E\mathbf1\in C_q^\perp,\qquad
 \rho_0=0\text{ for even }PQ,\quad \rho_0\in\{1/3,1/6\}\text{ otherwise}. \tag{3}
$$
Here $B_0=0$. The extra bit must be retained even when the Lucas factor has no old prime.

We detail the arithmetic since references can have negative signs or nonunit norms. In $\mathbb Q(\zeta_N+\zeta_N^{-1})$ put $\xi=\zeta_N+\zeta_N^{-1}$, $s=1$ for $n=N$ and $s=-1$ otherwise. The norm of $B=P^2-2Q-sQ\xi$ is the homogeneous factor $C_n=\Phi_n(\alpha,\beta)$. As in the [comparison lemma](comparison.md), $B$ has at most one odd valuation at failure, at a degree-one place over $q$. Indeed the order at a divisor prime $\ell$ is $n/\ell^{v_\ell(n)}\mid\ell\pm1$. This excludes two and all smaller index primes. Every other prime is primitive with unchanged valuation. Reduction of $B$ specifies $\xi$ uniquely at any such prime since $\ell\nmid Q$.

Test the real unit $E_r(\zeta_q)=\zeta_q^{(1-r)/2}(1-\zeta_q^r)/(1-\zeta_q)$ from the smaller field. At $q$ it reduces to $r$, giving a multiple of $\lambda_q(r)$. At the real places its signs are $S_r(j)$. The negative signs of $B$ give the stated prefix or its complementary suffix by monotonicity of cosine. For real roots $B$ is totally positive. A full set of signs contributes $[\mathbb Q(\xi):\mathbb Q(\zeta_q+\zeta_q^{-1})]\lambda_q(r)$ modulo two.

Use quadratic Hilbert reciprocity on $B/R$ against this unit. For the following choices $R\equiv B\pmod4$ and both are units at two, so dyadic symbols are trivial by the [unramified criterion](comparison.md#2-choose-a-reference-to-handle-two).

* If $4\mid Q$, use $R=1$. If $P$ is even take $R=\pm(2+s\xi)$ with the sign congruent to $-Q$ modulo four. Its signs are constant. A divisor prime would force the reduced root of unity to be $\pm1$, so only $q$ is possible. Its place is unique of degree one. The overall sign is needed for the congruence.
* If $Q\equiv2\pmod4$, take $R=5-2\xi$. It is totally positive. Its relative norm down to the field of conductor $q$ is 1 modulo four. Indeed remove a repeated prime once. The trace of $\xi$ then vanishes by summing its lifts, and the lower conductor remains a multiple of $q$. For a repeated 2 the two lifts have opposite cosines, including the step from $4m$ to $2m$ for odd $m$. Thus reciprocity in the smaller field, or the norm compatibility of Hilbert symbols, gives zero reference contribution. See [descent](descent.md#2-what-removing-a-prime-does).
* If $PQ$ is odd take $R=-1\pm\xi$ matching the coefficient of $\xi$ modulo four. A prime of $R$ forces the reduced $N$th root to satisfy $X^2\pm X+1=0$, so its order divides 6. Only $q$ is possible, again with one degree-one place. Its bit is absorbed in $E$. Its negative real signs correspond to $j<N/3$ or $j>N/6$. Neither boundary is a unit position when integral. This gives $\rho_0$ after allowing a full set of signs.

At every odd place the symbol against a unit is its quadratic residue character to the valuation. Adding up the real and finite bits proves (3). For real roots in the two cases of §2 of [the return theorem](return-rank.md), $H>2$ there ensures $2+s\xi$ is a unit since the order after removing $q$ exceeds two. The relative degree is even. A return then gives $E=1$ with both prefixes empty, impossible. This argument for those real returns does not need (1) or any rank estimate.

## 2. Why a small deficiency forces exact agreement

We prove $Y=0$. Full rank is immediate. Otherwise suppose $Y\ne0$, necessarily nonconstant. The $K$ translates $Y(y/i)$ for $1\le i\le K$ are dependent by (3), so a nonempty subset $I$ has sum zero. Extend $Y$ by zero at zero and work over $\overline{\mathbb F}_2$. For each nonidentity $q$th root $z$, its additive transform is
$$
 \widehat Y(z)=E+\sum_{t=N\rho,N\rho_0}\sum_{|j|\le t} u(j)z^j,\qquad u(j)=[(j,a)=1],
$$
summing both occurrences if equal. The positions divisible by $q$ cancel in opposite pairs, including two copies of zero if $a=1$. The dependence gives $\sum_{i\in I}\widehat Y(z^i)=0$.

Multiplying an inner sum by $1+z^a$ cancels everything except the two ends, by periodicity. With $k=\lfloor t\rfloor$ the two lists are $[-k,-k+a-1]$ and $[k+1,k+a]$, weighted by $u$, even when they overlap. They are within $[-t,-t+a]$ and $[t,t+a]$. This boundary calculation is why the number of prime factors does not enter the degree estimate separately.

Choose $1\le d\le4K$ with $6dN\rho$ within $q/(4K)$ of a multiple of $q$, by pigeonholing $4K+1$ multiples modulo $q$. Set $b=6d$. Then $bN\rho_0$ is already a multiple of $q$. At $z^b$ subtract these multiples of $q$ from the corresponding endpoint exponents with their respective signs. This gives
$$
 \widehat Y(z^b)=R(z),\qquad R(X)=E+\frac{L(X)}{1+X^{ab}},
$$
where $L$ is Laurent with exponents in $[-q/(4K),ab+q/(4K)]$. The denominator is nonzero at all these roots by (1). The rational function is nonconstant. Otherwise the transform is constant away from 1, which by inversion would make $Y$ constant off zero.

Now $\sum_{i\in I} R(X^i)$ is nonzero. In the expansion at infinity the highest nonconstant power occurs uniquely, at the largest $i$ if its exponent is positive, the smallest if negative. Clearing $\prod_{i=1}^K(1+X^{iab})$ gives a nonzero Laurent polynomial of exponent range at most
$$
 abT+2Kq/(4K)\le24aKT+q/2<q.
$$
It vanishes at every nonidentity $q$th root by the dependence, and also at 1 since $K\ge2$ leaves a denominator factor in each term. This contradicts the root bound. This adapts [the two-prime calculation](mixed_rigidity.md) by compressing the two boundaries of a single periodic filter.

## 3. Reading the angle from a periodic word

Reduce each of $N\rho/q,N\rho_0/q$ modulo $a$ and fold about $a/2$, obtaining $s,s_0\in[0,a/2]$. Thus $s=a\|D\rho\|$. The two masks $B_{qs}, B_{qs_0}$ agree up to a constant by §2. Indeed extending a symmetric interval by $aq$ on both sides adds twice $\varphi(a)$ per residue. Reflection of a cutoff about $aq/2$ changes the count by $\varphi(a)$ modulo two by complementation. Integral boundary points in this reduction are multiples of $q$ since $q>3$ and $6N\rho_0$ is a multiple of $q$.

For $0<x<1/2$ consider the consecutive integers $i$ with $|i+x|\le s$. In order of increasing distance they are
$$
 0,-1,1,-2,2,\ldots
$$
up to some length $L_s(x)\le a$. At $x=y/q$ the mask is the sum of $u(y+iq)$ over this list. The length takes at most two consecutive values with at most one break. Indeed consecutive distances in the list are $j+x,j+1-x$ for $j\ge0$. Also
$$
 \int_0^{1/2} L_s(x)\,dx=s
$$
by summing lengths on a full period and using symmetry.

**Word lemma.** For $a>2$, the binary words on a complete residue system $y\bmod a$ given by the first $L$ terms distinguish all lengths $0\le L\le a$, except that 0 and $a$ both give zero. Only these lengths give constant words.

To see this, permute the argument by $q$ to use $u(y+i)$. In the cyclic polynomial ring modulo $X^a-1$, write $U(X)=\sum_{j=0}^{a-1}u(j)X^j$. Let $A$ be the odd part of $a$ and $c=a/A$. At a primitive $A$th root $z$ in characteristic two, $U(z)=1$. Indeed reducing the units to $A$ is bijective, and summing primitive powers gives $\mu(A)$, equal to one in this field. The modulus has a zero of order $c$ at $z$.

A constant word, on taking its difference under shift by one, gives $X^L+1$ times a monomial times $U$, zero modulo the modulus. For $0<L<a$ this is impossible since a zero of order at least $c$ requires $a\mid L$. The two endpoint words are zero by evenness of $\varphi(a)$. Odd lengths give words symmetric about 0 and even lengths about $1/2$ in the argument $y$. Equality between parities forces invariance under translation by one, hence constancy.

For distinct interior lengths of the same parity, write them as $2r+\eta,2t+\eta$, $r<t$, $\eta=0$ or 1. Taking one shift difference of their sum would require
$$
 (1+X^{t-r})(1+X^{t+r+\eta})
$$
to vanish to order at least $c$ at $z$, by subtracting the two lists of endpoints. Both exponents lie strictly between 0 and $a$, with the first strictly below $a/2$. For odd $a$ neither can vanish there. For even $a$ the first cannot vanish and the second can only have a simple zero, since its only possible multiple of $A$ is $A$ itself. This proves the lemma.

**Compare the two lengths.** Partition $(0,1/2)$ at the two breaks, ignoring break points. A piece of length greater than $a/q$ contains $a$ consecutive sample positions $y/q$, so the words agree up to the same constant there. For $a>2$ neither can be the complement of another, since their weights are even when $a$ is odd, and for even $a$ we need the following additional check. If two interior words differ by a constant, shift differences still agree. For equal parity the same polynomial proof applies. For opposite parities both reflections preserve either word because adding a constant preserves reflection symmetry. This again forces constancy. Hence on long pieces lengths agree, except possibly for the two endpoints. For $a=2$ the three words are zero, the parity word and one, with exactly the same implication for lengths.

The total length of short pieces is at most $2a/q$. Every positive-length reference piece has length at least $1/6$ since $6s_0$ is integral, so contains a long piece. An interior reference has $s_0=a/6$ or $a/3$. For $a\ge3$ both possible lengths are interior, since they bracket $2s_0$ and at an integral $2s_0$ only that length occurs on open pieces. For $a=2$ an interior reference uses the parity word on a long piece, forcing the additive constant to vanish. Hence the endpoint length on the other long piece must also agree. For $a=1$ the two lengths are just the bits 0 and 1. In the interior both occur for the reference, so complementation is impossible since both length functions are nonincreasing.

Consequently for an interior reference the lengths agree on all long pieces. Since every reference value occurs on a long piece and each range has at most two adjacent values, the lengths differ by at most one on the remaining pieces. Thus $|s-s_0|\le 2a/q$ by integration. For an endpoint reference the long pieces require endpoint lengths throughout, the same endpoint on each since $L_s$ takes adjacent values only (for $a=1$ use the common additive constant). Hence $s$ is within $2a/q$ of an endpoint. These bounds imply (2), even with the stated slack, since folding and passing from $\rho$ to $\theta/\pi$ preserve distance to the half-integer or sixth-integer grid.

## 4. When the larger prime is repeated

Suppose now $Q\equiv2\pmod4$, $N$ odd, $a>1$, $q^2\mid N$. By §§2–3 we have $B_{N\rho}=0$ and $E=0$, since the filter has even weight and the comparison has empty reference. In this case $E$ is precisely the old valuation parity, as the relative degree is even. Write $k=\lfloor N\rho\rfloor$. We need the sharper conclusion
$$
 k\equiv0,-1,\text{ or }(aq-1)/2\pmod{aq}. \tag{4}
$$

Fold the integer cutoff by reflection to $0\le k'\le(aq-1)/2$, replacing a large remainder $j$ by $aq-1-j$. This preserves the mask. Count all residues now, including zero where the signed interval contributes zero by pairing and $u(0)=0$. Taking a difference with step $a$, the allowed entries in $[-k',-k'+a-1]$ and $[k'+1,k'+a]$ must coincide modulo $q$. Each list is injective there. All matched displacements equal a single multiple $v q$ since their range has length at most $2a-2<q$. Translation by $vq$ therefore preserves the units modulo $a$. This requires $a\mid v$ by the Chinese remainder theorem. The displacements have average $2k'+1$ up to an error of at most $a-1$, so $vq=0$ or $aq$. In the first case the sets match without translation. If $k'\ge1$, the first allowed position at or after $-k'$ is at most $-1$, impossible for the second list. In the second case the first allowed position at or after $k'+1$ must be at least $aq-k'$. If $k'<(aq-1)/2$, the coprime position $(aq-1)/2$ contradicts this. This proves (4).

Use the [two crossing identities](support.md#1-the-two-equations-for-arbitrary-support) with repeated prime $q$. They hold here because no larger prime can return, and make no order assumption on the smaller primes. On nonzero residues write $H(x)=[x>q/2]$, $I(x)=H(1/x)$, $T_i f(x)=f(ix)$ and $F=\sum_{w\mid a}T_{1/w}$. The oriented table counts the positive positions up to $k$ prime to $aq$ by residue modulo $q$, modulo two. At 0 or $-1$ in (4) this table is zero, so the first identity requires $FI$ constant. At the midpoint the table is $FH$ up to constants by inclusion-exclusion, so the second requires $F(1+T_2)I$ constant.

Neither is possible. After inverting the argument, take the additive transform at frequencies $z^{2a}$ or $z^{4a}$ respectively for each nonidentity $q$th root $z$ in characteristic two. Since $\sum_{j=(q+1)/2}^{q-1}z^{2j}=1/(1+z)$, constancy requires the same bit at every such $z$ for
$$
 R(X)=\sum_{w\mid a}\frac1{1+X^w}
 \quad\text{or}\quad R(X)+R(X)^2
$$
respectively. Each has coefficient one at $X$ in its expansion at zero, and common denominator $1+X^a$ or its square. Subtracting the target and clearing denominators gives a nonzero polynomial of degree at most $2a<q-1$. This proves the additional conclusion.

The oddness restriction in (4) is deliberate. For $a=6,q=73$, the folded cutoff 217 gives zero although $aq/2=219$. Neither 218 nor 219 is a unit. The angle estimate allows this ambiguity.

## Checks and scope

[Integer audit](audit_angle.py) checks 6,901 length words and 473,280 folded comparisons, including 271 matches up to constants. A separate test evaluates 1,940 unit symbols on 403 Lucas inputs directly by the trace recurrence and Jacobi symbols. These include 27 extra reference contributions from nonunit reference norms, 166 complex inputs and 28 cases of $q$ dividing the norm. The symbols test the identity before imposing failure. The program computes the sign rank in the example. Run `python3 -B audit_angle.py` with SymPy.

The comparison uses standard quadratic Hilbert reciprocity, cyclotomic integer rings and the local norm criterion as in [the earlier comparison](comparison.md#inputs-and-checks). The arguments here are on paper. This is neither a proof of a general rank bound nor a proof of Granville's eventual assertion. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks. No priority claim is made.
