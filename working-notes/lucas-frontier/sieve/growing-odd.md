# Three small multipliers for every exponent of the largest prime

**Proof draft for independent review.** Ian Doxsee used Astra 6.3 extensively. This argument generalizes the [odd lift in §2 of Zero lifts](zero-lifts.md) and uses a new elementary observation about divisor sums. The [Lean isolation lemma](DivisorWindow.lean) checks the small-window step in §1. The remaining argument is on paper. The conclusion is conditional on a rank inequality at one prime. There is no numerical search limit on that prime.

Let $M>1$ be odd and squarefree, $q$ a prime with $q>4M$, $h=(q-1)/2$, and $m=Mq^e$ for any $e\ge1$. On the $h$ opposite pairs of nonzero residues modulo $q$ take the binary span $C$ of the translates of all rows
$$
 S_u(y)=\lfloor uy/q\rfloor-\lfloor y/q\rfloor\bmod2,
 \qquad u>0\text{ odd},\quad q\nmid u.
$$
Write $\delta=h-\dim C$, $K=\delta+2$, $T=K(K+1)/2$.

**Claim.** If $\delta=0$ or $q>8M^2KT+2$, every proper nonempty prefix at $m$ is detected by [the conservative test](odd-rays.md#1-two-repeated-primes-cannot-both-be-needed). Thus for nonreal roots, coprime nonzero $P,Q$ and either $2\mid P$ or $4\mid Q$, there is a witness at
$$
 n=2^a M q^e > \frac{2\pi c_a\sqrt Q}{\min(|P|,\sqrt{4Q-P^2})},\qquad
 c_1=2,\quad c_a=1\text{ otherwise}.
$$
A witness is a prime outside $P^2-4Q$ first dividing $U_n$ at positive index $n$ with odd valuation, for $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. This last implication uses [Odd rays §4](odd-rays.md#4-application-at-both-parities), including the earlier quarter obstruction for $a\ge2$.

Both exponents are unrestricted. The number of primes in $M$ has no separate cap. Only the comparison at $q$ is used, even if $q$ can return. Full signature rank makes the size test linear in $M$. We do not assert a supply of primes of full or small-deficiency rank.

For example $M=1155=3\cdot5\cdot7\cdot11$ and $q=5003$ have $\delta=0$. One computation at 5003 handles **all** $2^a\cdot1155\cdot5003^e$ in this result. Before this argument the odd-part test in [Quarter bridge](quarter-bridge.md) took the whole odd modulus as its input. The test here has no dependence on $e$.

![Choosing the first divisor greater than the cutoff](growing-odd.svg)

## 1. A divisor sum cannot hide an interval

Write $f_j(x)=[1\le |x|_q\le j]$ using least absolute residue magnitude. For $1\le j<h$ the function
$$
 Y_j(x)=\sum_{d\mid M} f_j(dx)
$$
is nonzero modulo two. The same assertion holds for any divisor in place of $M$, including 1.

When $j<M$, take the smallest divisor $A$ of $M$ greater than $j$, and set $B=M/A$. Evaluate at $1/B\bmod q$. The arguments are exactly $d/b$ with $d\mid A,b\mid B$. For $b>1$ a hit would give $d=\pm by\bmod q$ with $1\le y\le j$. Since $d+by\le A+Bj<2M<q$ this forces integer equality, impossible by coprimality. For $b=1$ precisely the proper divisors of $A$ hit, an odd number by squarefreeness. This choice of scale adapts to arbitrarily large gaps between divisors.

For $j\ge M$ and $2j+M<q$ take $x=\lfloor j/M\rfloor+1$. Only the term $M$ misses since $j<Mx\le j+M<q-j$ and every proper divisor is at most $M/3$. For $2j+M\ge q$ complement the interval on the nonzero residues, which leaves the sum unchanged since $M$ has evenly many divisors. Doubling the complement gives the odd positions of magnitude at most $q-2j-2<M$. Apply the first argument to this length, since every divisor used there is odd. For $M=1$ nonvanishing is immediate. Replacing $dx$ by $x/d$ just rescales $x$.

## 2. The rank input

We use two consequences of the hypothesis.

1. $Y_j$ does not belong to $C^\perp$ for $0<j<h$.
2. For $0\le k\le (Mq-1)/2$, put $Z(x)=\sum_{|i|\le k,\ i\equiv x\bmod q}[(i,M)=1]$ modulo two. If the difference of $Z$ with each multiplicative translate lies in $C^\perp$, then $Z$ is constant on nonzero residues.

Full rank gives both immediately. Otherwise a counterexample would have at most $\delta+1$ independent translates on nonzero residues. For $Y_j$ a nonzero constant is excluded because $C$ contains a row of odd weight. Indeed multiplication by an odd primitive root permutes all nonzero residues in one even cycle, and the parity of its reversals within opposite pairs equals the parity of the whole permutation. More explicitly, $S_u(y)=H(uy/2)+H(y/2)$ with $H(y)=[y\bmod q>h]$, because $H(y/2)$ is the parity of the least residue of $y$ and $u,q$ are odd. Thus the sign bit counts a reversal using the half-residue orientation.

Here are details of the [short rational function argument](angle-lock.md#2-why-a-small-deficiency-forces-exact-agreement). Extend the word by zero at 0. For $Z$ this already holds by reflection. Take a nonempty dependence among dilates by $1,\ldots,K$, with the convention $x\mapsto x/i$. The additive transform at $X^q=1$, $X\ne1$, of the version $\sum_{d\mid M}f_j(x/d)$ is
$$
 \sum_{d\mid M}\frac{X^{-jd}+X^{(j+1)d}}{1+X^d}.
$$
The omitted zeros cancel since $M>1$. Multiplication by $1+X^M$ leaves exponents $-jd+[0,M-d]$ and $jd+[d,M]$. For $Z$ the same multiplication cancels the interior, leaving exponents $-k+[0,M]$ and $k+[0,M]$ by periodicity, with cancellation in overlaps.

Choose $1\le b\le 4MK$ such that $bj$ (or $bk$) differs by at most $q/(4MK)$ from a multiple of $q$, by the pigeonhole principle. Evaluate at $X^b$ and subtract those multiples, scaled by $d$ when appropriate. The transform now agrees with $R(X)=L(X)/(1+X^{Mb})$ where the Laurent numerator has exponents in $[-q/(4K),Mb+q/(4K)]$. It is nonconstant by additive Fourier inversion since the original word is nonconstant off zero. The dependence gives $\sum_{i\in I}R(X^i)=0$ at all nonidentity $q$th roots. Yet the sum cannot be the zero rational function. The highest nonconstant exponent at infinity survives uniquely from the largest $i$ if positive and the smallest if negative. Clearing the denominators for $1\le i\le K$ gives a nonzero Laurent polynomial of width at most $MbT+q/2<q-1$, a contradiction.

## 3. Squarefree base

Take $m=Mq$. A missed prefix through $k$ projects to $Z$ of §2 by pairing opposite residues. Testing at $q$ via $x=Mx'$ gives precisely the difference condition in §2, since inertia at $q$ acts on all the nonzero residues there. Thus $Z$ is constant away from zero.

For $1\le y\le h$, the integers $i$ with $|y+iq|\le k$ form an initial list in the order $0,-1,1,-2,2,\ldots$. Its length takes at most two consecutive values on two consecutive segments, by the distances $y,q-y,q+y,\ldots$. One segment has at least $M$ entries. If its length is $l$, the sum of the translates of $u(y)=[(y,M)=1]$ by those $l$ consecutive shifts of step $q$ is constant on a full period. Taking a first difference implies that $lq$ is a period of $u$, whose least positive period is $M$ by CRT and squarefreeness. Hence $l=0$ or $M$. Both give constant zero. If another segment occurs it differs by one term. In the first case the extra term at $y=1$ is one. In the second case the omitted last term at $y=h$ corresponds to $(Mq-1)/2$, a unit. Thus only the empty and full prefixes survive.

## 4. Every higher power

Suppose the assertion holds at $W=Mq^{e-1}$ with $e\ge2$. By [descent and telescoping](odd-rays.md) a missed proper prefix has exactly the unit positions $0<y<rW/2$ for $1\le r<q$. For $b=1,2,3$, the parity of
$$
 \sum_y\left\lfloor(b+tW)y/(qW)\right\rfloor
$$
is independent of positive even $t$ prime to $q$. Inertia contains the order-$q$ kernel used there. Specifically choose the odd lift of $1+kW$ with $bk\equiv t\bmod q$ and telescope the signs $S_{b,1+kW}$ over the kernel as in §2 of Odd rays. This works even if $b$ divides $M$. The same applies after complementing and multiplying a set of opposite pairs by a unit, since the missed condition is stable under both operations.

For $z\ne0\bmod q$, a whole block of length $W$ contains evenly many units in class $z$, namely $q^{e-2}\varphi(M)$. The first half block has counts
$$
 C_0(z)=\text{constant}+\sum_{d\mid M}H(z/d)\pmod2,
$$
by deleting multiples of the primes of $M$. Indeed $W/(dq)$ is odd, so the remaining half period gives $1+H(z/d)$. Thus $C_0$ is even under negation. For our prefix the counts are zero if $r$ is even and $C_0$ if odd. In either case the base floors $\lfloor ty/q\rfloor$ sum to a constant modulo two, since shifts by $q$ add even numbers and opposite residues give the sum $t-1$.

The remaining crossings are positive heights $u\le by/W$ with $y\equiv-u/t\bmod q$. Write $v=-1/t$.
* For $r=2g+1$ use $b=1$. Crossings at $u=1,\ldots,g$ begin after whole blocks. Hence $\sum_{i=1}^g C_0(iv)$ is constant.
* For $r=2g$ use $b=2$. Only the odd heights contribute since the full blocks cancel. Hence $\sum_{i=1}^g C_0((2i-1)v)$ is constant. These odd positions, after division by two and folding, form the last $g$ opposite pairs. Complementing gives the same first-list condition with length $h-g$.

A constant sum on the first $j$ pairs forces $j=0$ or $h$. Subtract its evaluations at $v/2$ and $uv/2$ for odd units $u$. By the identity in §2 this puts $\sum_{d\mid M} f_j(dx)$ in $C^\perp$, impossible for an interior $j$. Indeed the resulting sum is over $S_u(iv/d)$, with one occurrence for each $1\le i\le j$ and $d\mid M$.

Only $r=1$ and $r=q-1$ remain. In the first case use $b=3$. The only crossing is at $W/3$, so the tail from $W/3$ to $W/2$ has constant counts in nonzero classes. Its projection to opposite pairs is zero. The half block also projects to zero. But the projection below $W/3$ is
$$
 \sum_{d\mid M,\ 3\nmid M/d} f_{\lfloor q/3\rfloor}(z/d).
$$
Indeed after deletion by $d$, full periods cancel, and a remaining third or two thirds folds to the same length. This sum is nonzero by §1 applied to $M$ or, if $3\mid M$, to $M/3$ after rescaling. Boundary points at $W/3$ are nonunits when integral.

For $r=q-1$ complement and double. The set becomes the odd units $0<y<W$. Opposite class counts agree by reflection $y\mapsto W-y$ and the even full counts, so the base floors are still constant. Use $b=2$. The tail above $W/2$ projects to zero as before. So do all odd positions through $W$ and all units through $W/2$. Therefore the even positions below $W/2$ must project to zero. Divide by two. Deletion now gives $\sum_{d\mid M} f_{\lfloor q/4\rfloor}(z/d)$, impossible by §1 since every $W/(dq)$ is odd. This finishes the induction.

## Reproducing the checks

Run [audit_growing_odd.py](audit_growing_odd.py) with Python 3.9 or later. It computes the ranks from the ordinary rows, which include their translates in the span by the floor cocycle. For 515 small full-rank pairs through prime 251, it checks 839,317 proper base cutoffs. Including three additional larger examples, it tests 44,207 divisor intervals. Direct evaluation of the original floors detects all 622 selected higher cutoffs. A separate check of 72 Lucas terms uses [audit_outside.py](audit_outside.py). The tests do not establish the rank bound for other primes or formally verify the Fourier argument.
