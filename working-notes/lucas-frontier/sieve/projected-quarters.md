# Projecting past all fixed primes at the two quarters

**Proof draft for independent review.** Keep the [returning-prime hypotheses](lower-overlap.md). The roots are nonreal, the coefficients are coprime, $Q\equiv2\bmod4$, the index has odd radical $m=Mq$ with largest prime $q$, $M\ge5$, the index is outside $m,2m,4m$, a witness is absent and the old valuation at $q$ is odd. Write
$$
 X=m-2K-2,\qquad Y=M-2\lfloor K/q\rfloor-2,\qquad
 Z=M-2\min(K\bmod M,M-1-(K\bmod M))-2 .
$$
Fix $\varepsilon,\eta>0$ and a bound on the number of distinct prime factors of $m$. For all sufficiently large $m$ one cannot have
$$
              X\le m^{1-\varepsilon},\qquad |Z/M-\beta|\le m^{-\eta},
              \quad \beta=1/4\text{ or }3/4 .
$$
The [previous general fixed-center argument](projected-thirds.md#4-a-fixed-finite-set-of-forbidden-primes-for-every-fixed-center) required avoiding a finite set of small primes. Here **any primes may stay fixed**, even several at once. The same conclusion was already known for thirds and the midpoint.

**Idea.** Remove every fixed prime by a single projection. Each omitted divisor introduces a new term, now at a larger step. At quarters, these terms come in only two kinds. The odd comparisons determine one kind and doubling controls the other. A formal variable recording shifts lets us prove that no combination of the larger steps can absorb the smallest one.

![The projected equation when the fixed primes are three and five](projected-quarters.svg)

## 1. Counts indexed by the step

Pass to a hypothetical unbounded sequence and then a subsequence so each prime factor is fixed or tends to infinity. Write $M=AU$ where $A$ is the product of the fixed primes, possibly 1. Take $g=8A$. By [the endpoint estimates](lower-overlap.md#4-a-uniform-consequence-at-both-ends), $X\ge q>M$, $M\ge m^\varepsilon$, $1\le Y\le X/q$ for large $m$. Use $t\equiv1\bmod g$ with $N\le t\le2N$, $N=m^\tau$, $0<\tau<\min(\varepsilon,\eta)/4$. We will decrease $\tau$ later.

Work modulo two, writing $x$ for the shift $t\mapsto t+g$. Use positive integers $n=4^i e$, $i\ge0$, $e\mid A$ and put $c=ng$. Each step is fixed as $m$ grows. The equations below can be used for any finite set of steps and shifts, deleting $o(N)$ choices of $t$ which meet growing primes in a tested denominator or a required unit numerator. Indeed the moving unit arguments are $t+jg$ or twice this, with $j$ fixed, and the fixed factors are already avoided. Define
$$
 H(t)=\#\{1\le j\le X/t:(j,2m)=1\},
 \quad z=-cy M^{-1}/t\quad\text{with } M^{-1}\text{ taken modulo }2t .
$$
Write $G_a(z)=[|z|_2<a]$ for distance to an even integer. Sum over $1\le y\le Y$, $(y,2M)=1$ to define
$$
 O_n(t)=\sum_y G_\beta(z),\qquad E_n(t)=\sum_y G_\beta(1+z).
$$
Equivalently $E_n$ uses $1+G_{1-\beta}(z)$ since $t$ is odd. We write $\simeq$ for equality up to a function periodic in the progression index $(t-1)/g$ with fixed period, although its values can vary with $m$.

Two relations from [the mixed comparisons](projected-thirds.md#1-the-finite-identities) are
$$
 (1+x^n)O_n=x^n H,\qquad
 O_n\simeq E_n+(x^{2n}+x^{-2n})E_{4n}.                         \tag{1}
$$
Here is their derivation. Write $F_b(a)$ for the strict mixed test with $k\equiv(b-ay)M^{-1}\bmod 2b$ and $|k|_{2b}<b\beta$. It agrees with the actual count when $b$ is odd or twice an odd integer in our range and both arguments are units. The threshold lies at least $1/4$ away from an integer and the perturbation is $O(N(Y/M+m^{-\eta}))=o(1)$. In particular $O_n(t)=F_t(t+c)$ and $E_n(t)=F_t(c)$, the latter as a formal count even if $c$ is not a unit. The first relation uses the edge $t,t+c$, coprime since every prime of $c$ divides $g$. Its upper count is $H(t+c)$ since no wrap is possible.

For the second relation the sum of the two bits at $y$ for $O_n,E_n$ is $G_{1/2}(2z)$ by the [doubling identity](rational-lifts.md#2-turn-odd-pairs-into-opposite-pairs). The tests $F_{2t}(t+2c),F_{2t}(3t+2c)$ use the two lifts of $t+2tz$ modulo $2t$ to residues modulo $4t$. Their bits sum to $1+G_{1/2}(2z)$ for either quarter. Fold the second numerator to $t-2c$ before swapping. This uses only the formal count, so $3t+2c$ need not be a unit. Both pairs are units of opposite parity, so the upper counts are zero and we may swap. Fold the numerator $2t$ modulo twice $t\pm2c$ up to sign. This gives $F_{t\pm2c}(4c)$ as claimed, with the list length absorbed into a constant.

## 2. One projection removes the whole fixed part

For $n=4^i$ we claim
$$
       \sum_{\substack{e\mid A\\e\equiv\pm1\bmod8}} E_{en}
       + \sum_{\substack{e\mid A\\e\equiv\pm3\bmod8}} O_{en}\simeq0.       \tag{2}
$$
For example at $A=15$ this reads $E_n+O_{3n}+O_{5n}+E_{15n}\simeq0$.

Sum the [mixed identities](cross-gaps.md#1-replace-squares-by-mixed-terms) over every unit lift to $m$ of the ratio $c/t$ modulo $Uq$. The ratio is defined and is not $\pm1$ modulo $U$ since $U/N\to\infty$. Every upper overlap vanishes. Indeed $cx_1\equiv\pm t x_2\bmod Uq$ for odd positions through $X$ would require ordinary equality by $(t+c)X<Uq$, impossible by parity. Downstairs the forward and reverse sums therefore agree. Each sums over our $y$ and positive odd $w\le Z$ prime to $M$, with respectively
$$
 tw\equiv\pm cy\bmod U,\qquad cw\equiv\pm ty\bmod U .
$$
Indeed only one sign can fit, and for each hit the unit ratio modulo $A$ is uniquely determined by $w,y$ and the sign. This works also at $A=1$.

Coprimality with $U$ is automatic. Expand coprimality with $A$ by inclusion-exclusion, putting $w=(A/e)v$ for $e\mid A$. In the forward sum we have $tv\equiv\pm(ec/A)y\bmod U$. Counting signed representatives gives integers
$$
 k\equiv(t-(ec/A)y)U^{-1}\bmod 2t,\qquad
             |k+ecy/M|\le teZ/M .
$$
The two signs have been accounted for by allowing $v$ of either sign, with $v=0$ impossible. The perturbation again tends to zero and $te\beta$ has distance $1/4$ from an integer. Since $k/t\equiv1+ez\bmod2$, counting a progression of spacing two inside the strict interval of radius $e\beta$ gives the bit $G_{|e\beta|_2}(1+ez)$. Adding two to the radius adds two points and reflecting a radius about one preserves parity off the boundary. This is the $E_{en}$ bit when $e\equiv\pm1\bmod8$, and the complement of the $O_{en}$ bit otherwise.

For the reverse sum put $a=cA/e$. The signed test is
$$
 k\equiv(a-ty)U^{-1}\bmod 2a,\qquad |k+ty/U|\le cZ/U .
$$
Here $k$ is odd and $cA\beta$ is even. Consequently the count depends only on $t$ modulo $2a$ for each fixed $m$. All the reverse terms are periodic. This proves (2).

## 3. The smallest shift cannot disappear

First solve (1) and (2) formally as homogeneous equations over the rational function field $\mathbb F_2(x)$, ignoring the periodic errors. Every solution has $H=0$. Otherwise normalize to $H=1$ and take the order at zero, denoted by $v$ with $v(0)=+\infty$. Then
$$
 O_n=\frac{x^n}{1+x^n},\qquad
 E_{4n}=\frac{x^{2n}(E_n+O_n)}{1+x^{4n}} .
$$
In particular $v(O_n)=n$. For each fixed $e\mid A$ and $n=4^i e$, induction gives $v(E_n)\ge 2n/3-C$ for some common constant $C\ge0$. Indeed $v(E_{4n})\ge 2n+\min(v(E_n),n)$. Now use (2) at $n=4^i$. Every term other than $E_n$ has order at least $2n-C$ since its index is at least $3n$. Thus $v(E_n)\ge2n-C$. For large $n$ this exceeds $n$, forcing $v(E_{4n})=3n$ by the recursion, contrary to $v(E_{4n})\ge8n-C$.

Only finitely many rows are needed. Use the recursions to express every variable in terms of $H$ and the finitely many $E_e$, $e\mid A$. In this finite-dimensional space a basis of all the resulting rows can be chosen among them. Since their common kernel lies in $H=0$, a linear combination gives the coordinate $H$. Substitution uses only finitely many recursions. Clearing denominators thus gives a finite combination of the original rows equal to $D(x)H$ for a nonzero polynomial $D$. Applied to the actual counts it gives a periodic error on the right. Multiplication by $1+x^b$ for a common period $b$ kills this error without killing the polynomial. We obtain
$$
                      \sum_{j\in J} H(t+jg)=0
$$
for a fixed finite nonempty set $J$ of nonnegative integers. This is valid outside $o(N)$ choices of $t$ because only finitely many translates enter. The algebraic argument treats $H$ as an unknown and does not assume independence of actual counts.

## 4. Contradiction from the top counts

Choose $\tau$ also below $1/(4|J|)$, which is possible since the formal elimination depended only on $A$. The [shifted reciprocal argument](projected-thirds.md#4-a-fixed-finite-set-of-forbidden-primes-for-every-fixed-center) works for these distinct shifts. To spell this out, use the periodic parity of the count of integers prime to $2A$ through a real limit, of period $4A$. It takes both values on open intervals since it jumps at one. Inclusion-exclusion for the growing prime factors puts the limits at $X/(a(t+jg))$ with $a\mid m/A$. Those of bounded scale $X/(aN)$ can be fixed by restricting $t/N$ to a fixed open subinterval after taking subsequences. Each remaining coordinate has uniform marginal by reciprocal differencing.

In any fixed integer frequency combination using a nonzero main coefficient ($a=1$), expand the reciprocal functions in $t/N$ to order $|J|$. The coefficient of $(t/N)^{-k}$ is $X/N^k$ times the sum of the main frequencies weighted by $(-jg)^{k-1}$, plus $o(X/N^k)$ from the growing divisors. By Vandermonde invertibility the largest coefficient in magnitude is at least a constant times $X/N^{|J|}$, tending to infinity and bounded by a fixed power of $N$. Dividing by this largest magnitude and passing to a subsequence gives a nonconstant polynomial in $N/t$ without constant term, with convergence of every fixed derivative since the remainder costs $O(X/N^{|J|+1})$ before normalization. Thus [shifted differencing](three-inversions.md#4-the-last-phase-cannot-be-cancelled) gives vanishing of the normalized exponential sum. The main coordinates are jointly uniform and independent of all growing-scale deletion coordinates. Since all their discontinuities have measure zero, both parities of the sum of top counts occur with positive limiting proportions. This is the required contradiction.

The quarter proof uses that every odd multiple of a quarter folds to the original threshold or its complement, and that a single doubling reaches the midpoint. Other denominators may introduce additional independent counts. This is not an exclusion of arbitrary cutoffs.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics and verification.

The [finite audit](audit_projected_quarters.py) tests the lift, fold, divisor and projection calculations at both quarters. [ProjectedQuarters.lean](ProjectedQuarters.lean) checks the contradiction in §3 in an additive group filtered by order, assuming the recursions on orders and the projection equation. Its finite set is the divisors other than one and one chooses $C$ large enough for the finitely many initial orders. The arithmetic inputs, passage to the rational function field and analytic argument remain paper proofs.
