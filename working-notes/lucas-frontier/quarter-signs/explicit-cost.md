# One fixed height constant and a conditional emptiness test

**Follow-up.** A [second computation](one-constant.md#multiplicity-one-under-the-eight-unit-hypothesis) extends the conditional conclusion below to multiplicity one. The [tail calculation](tail-cost.md) relaxes the height hypothesis for the odd-multiplicity goal beyond 606.

[Integer certificate](explicit-cost.py) · [Run log](explicit-cost.txt) · [Earlier two-constant estimate](finite-bridge.md)

Take an admissible Lucas pair as in the [uniform theorem](granville-proof.md). Write $g=α/β$, $h=\log\max(|α|,|β|)\ge (\log2)/2>1/3$. All logarithms are natural. This note gives a paper reduction and a finite computation. **The numerical hypothesis below is open.** The reduction uses only one constant, fixed before bounding either indices or coefficients.

## The input and its limits

For each $n>30$ take the split $n=mk$ below. Put $F=\mathbb Q(ζ_m)$ for a primitive root $ζ_m$, $E=F(α)$, $x=g^k/ζ_m$. Assume for these triples only
$$
 kh\le \frac{24}{23}(R_E(x)+T(E/F))+C\,[F:\mathbb Q]^{1/8}(1+δ_F). \tag{1}
$$
Here $R_E$ measures the radical of $(x,1-x,-1)$, $T$ is the relative ramification charge, and $δ_F$ the log root discriminant, all with the [original normalizations](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/FieldTerms.lean). A single primitive root per triple suffices. The [upstream theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean) ensures some $C\ge0$ since $[E:F]\le2$, with fixed parameters $(ε,b,u)=(1/23,2,1/8)$. The height of $x$ is $kh$. This choice keeps the base cost independent of the coefficients while allowing the roots to vary.

* Any numerical upper bound on $C$ gives a finite computable box via (4) below.
* **If (1) holds with $C=8$, there are no odd-multiplicity exceptions above 30.** This only needs the restricted inequality. It would suffice to show (1) separately for the still untested triples. No assertion about the size of an unrestricted abc constant is needed.
* Unconditionally, the finite boxes actually checked below contain no odd-multiplicity exception. In particular a failure would force the left side of (1) minus its radical and ramification terms to exceed eight times the base cost, at every choice of primitive root for that split.

Inspection of [the extraction](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/HigherAbc/ExceptionalEquation.lean) shows a contradiction over a cofinal ultrafilter on candidate coefficient functions. The [effective degree interface](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/UniformBound.lean) explicitly distinguishes degree control from height and Diophantine constants. Even at arity two, where the exceptional polynomial is trivial, there is no numerical $C$ in the checked statement. Replaying that theorem does not certify $C=8$.

## Choosing few primes for the base field

Put one copy of 2 into $m$ if it divides $n$. Start with $m=1$ otherwise. Add the smallest remaining distinct prime, once, as long as the sum $S$ of reciprocals of the remaining distinct primes exceeds $4/5$. Call the remaining list $L$, write $t=|L|$, and put $k=n/m$. Then
$$
 m\le3k^{1/12},\qquad n\le3k^{13/12},\qquad
 m>2\implies k\ge5005. \tag{2}
$$

Indeed, let $p$ be the last prime added, assuming $m>2$. The sum of reciprocals of $p$ and the $t$ omitted primes exceeded $4/5$. Compare with consecutive primes starting at $p$. For $p=3,5,7,11$ this requires respectively $t\ge4,11,25,48$. The product of the first $t$ primes strictly after $p$ exceeds or equals both $5005$ and $(p\#/3)^{12}$ where $p\#$ is the product through $p$. The script checks these integer inequalities and the reciprocal sums by exact arithmetic.

For $p\ge13$ one has $t\ge12π(p)$ where $π(p)$ counts primes up to $p$. The script checks $p<200$ by the same comparison. For $p\ge200$, each block of 30 consecutive integers contains eight residues prime to 30. Thus $π(p)\le8p/30+11$. If $t<12π(p)$ the reciprocal sum starting with $p$ is at most
$$
 \sum_{j=0}^{\lfloor t/8\rfloor}\frac8{p+30j}
 \le\frac8p+\frac8{30}\log\left(1+\frac{30t}{8p}\right)
 \le 0.04+\frac8{30}\log 16 <4/5.
$$
Consequently $k\ge p^t\ge m^{12}$ and $k>5005$. The cases $m\le2$ are immediate. Estimates above allow shared primes in $m,k$.

## The failure inequality

The quadratic relative order $\mathcal O_F[α]$ has discriminant $(P^2-4Q)$ if $[E:F]=2$. The relative field discriminant divides it, and the different dominates the ramification charge even with wild ramification. Thus
$$
 T(E/F)\le\tfrac12\log|P^2-4Q|\le h+\log2.
$$
For $E=F$ the charge is zero. Also $[F:\mathbb Q]=φ(m)$ and $δ_F\le\log m$ by the cyclotomic discriminant formula. For $m=1,2$ both fields of roots of unity are rational and the base cost is exactly one.

Assume there is no simple primitive prime. Outside $Q$ both roots are units. Each contact at $1-x$ contributes once to the radical. Twice the radical outside $Q$ is at most the multiplicity sum plus the weight of the simple contacts. The former is at most $kh+\log2$. For simple contacts over $m$ use the total weight bound $\log m$. Elsewhere $ζ_m$ retains order $m$. An exact order $n$ for $g$ would give a simple primitive prime by the divided difference argument in the [local proof](granville-proof.md). Indeed, over $P^2-4Q$ the order would be one, over a prime dividing $n$ the residue order could not be $n$, and over 2 the order of $g$ divides 1 or 3 since $g$ belongs to a field of degree at most two over $\mathbb Q$.

All remaining simple contacts have old order. For each $p\in L$ the prescribed factor $1-g^{k/p}/ζ_m^s$, $ps\equiv1\pmod m$, costs at most $(k/p)h+\log2$. These factors cover the old contacts, including the case $m=1$. Places over $Q$ contribute at most $\log |Q|\le2h$ to the radical. Therefore, writing $B_F=[F:\mathbb Q]^{1/8}(1+δ_F)$, (1) implies
$$
 A h\le \tfrac{23}{12} C B_F+(3+t)\log 2+\log m,
 \qquad A=\tfrac{11}{12}k-\sum_{p\in L}k/p-6. \tag{3}
$$
The one copy of $\log m$ on the right pays for simple contacts only. Multiplicities at those places were already counted.

Here $A\ge k/9$ and $A\ge13/4$. To check this, $k\ge16$ by (2) and $n>30$. For $t\le1$ use $S\le1/3$. For $t=2$ the pair $3,5$ forces $k\ge30$, and otherwise $k\ge21$ with $S\le1/3+1/7$. For $t=3$ use $k\ge105$ and $S\le1/3+1/5+1/7$. For $t\ge4$, $k\ge1155$ and $S\le4/5$ suffice.

## Bounding both variables at once

Let $M=3k^{1/12}$. Using $2^t\le k$, every failing triple satisfies
$$
 \frac{k}{27}< \frac{23}{12} C M^{1/8}(1+\log M)+\log(8kM),
 \qquad
 h\le \frac{23}{39}C+\frac{24}{13}\log2. \tag{4}
$$
For the height bound use (3) directly if $t\le2$, since then $m\le2$. If $t\ge3$ and $m\le2$, use $9((23/12)C+\log(16k))/k$ with $k\ge105$. For $m>2$ use nine times the right side of the first inequality divided by $k$, with $k\ge5005$. Each coefficient after division decreases in $k$ on the corresponding interval, by differentiation. At $k=5005$ we have $\log M<2$, $M^{1/8}<2$, $\log(8kM)<14$. These estimates imply the stated bound.

One can double an integer $K$ from 5005 until (4) is violated strictly at $K$. The right side divided by $k$ decreases to zero, so $k<K$ and $n\le 3K^{13/12}$. The coefficient bounds are $|P|\le2e^h$ and $|Q|\le e^{2h}$. As $C$ grows this gives $n=O(((C+1)\log(C+2))^{104/95})$, by substituting a sufficiently large constant times $((C+1)\log(C+2))^{96/95}$ for $K$.

## The numerical certificate

When $C=8$, (4) already fails at $k=5005$ since $92+14<5005/27$. Thus $m=1$ or 2. Now apply (3) separately at each index with $B_F=1$. At $n=42$ we improve the estimate to keep the enumeration small. Here $m=2,k=21$. Use
$$
 (X^{21}+1)/Φ_{42}(X)=X^9-X^8+X^7+X^2-X+1.
$$
This polynomial contains the factors for orders 2, 6, 14. Every old contact away from 2 and $Q$ has such an order. Over 2 the reduced order divides 3, so the factor $X^3+1$ covers these contacts as well. After homogenizing at $α,β$ its absolute norm per degree costs at most $9h+\log6$. This replaces $10h+2\log2+\log2$ in (3). Equivalently, increase $A$ by one and replace the additive logs by $3\log2+\log6$.

Run `python3 explicit-cost.py`. The script uses rational enclosures of logarithms and exponentials. Negative $P$ gives the same divisibilities by $U_j(-P,Q)=(-1)^{j-1}U_j(P,Q)$ for $j>0$. For positive $P$ the excluded degenerate pairs are $(1,1),(2,1)$. Indeed a root-of-unity ratio forces $P^2/Q=2+g+1/g$ to be an integer between zero and four, hence $Q=1$ by coprimality. Each tested term is stripped by repeated gcd against the discriminant and every preceding positive term. An exact integer square test then detects a failure of odd multiplicity, independently of (3). At these indices 2 cannot first appear since modulo 2 either $U_2$ vanishes, $U_3$ vanishes or every positive term is odd. A prime dividing $Q$ also cannot occur by coprimality. This certificate concerns odd multiplicity only. A prime appearing three times may certify success in the enumeration.

The [run](explicit-cost.txt) checked **2,680,480** admissible triples with $P>0$ in 109 index-specific boxes. The largest index tested was 420. This is not a single rectangular census through 420. [A second program](explicit-cost-cross.py) checks both dominant boxes, at 36 and 42, by evaluating the homogeneous cyclotomic polynomials and removing all powers of primes dividing the index. It finds no square among 2,563,914 values. The polynomials are obtained by writing $Q^{φ(n)/2}g^{-φ(n)/2}Φ_n(g)$ in $P^2,Q$ using $g+g^{-1}=P^2/Q-2$. The [square-class argument](audit-varying-field.md) explains the necessary condition. The main computation works directly with the recurrence and does not require that reduction.

## A weaker sufficient target

The same conditional emptiness test even works if $[F:\mathbb Q]^{1/8}$ in (1) is replaced by **$[F:\mathbb Q]^4$**, keeping $C=8$. The bound (4) was for the smaller exponent. For this alternative use (3) with the larger exponent and argue as follows.

* For $m=1,2$ the input is unchanged. When the last prime added is 3 we have $m=3$ or 6, $[F:\mathbb Q]=2$ and $δ_F=(\log3)/2<0.55$. The constant term in (3) is then below 381. If $t\le5$, the remaining primes start at 5 or higher, with $S\le1/5+1/7+1/11+1/13+1/17<0.58$. Thus $A>k/3$, $Ah>k/9$ and the right side of (3) is below 390, impossible at $k\ge5005$. For $t\ge6$ one has $k\ge 5\cdot7\cdot11\cdot13\cdot17\cdot19>10^6$, so $k/27>381+\log(48k)$.
* For a last prime at least 5, the comparison above gives $k\ge7^{11}>10^9$. Since $M^4=81 k^{1/3}$, the right side of (3) is at most $(46/3)81 k^{1/3}(1+\log M)+\log(8kM)$. At $10^9$ it is below $6\cdot10^6<10^9/27$, and dividing by $k$ gives a decreasing bound.

In particular the degree growth allowed in a future effective estimate can be substantially larger than a small fractional power. The sensitive input remains the low-degree specialization.
