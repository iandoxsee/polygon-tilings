# Bounds from one constant and the square-class reduction

[Lean proof](OneConstant.lean) · [Build log](one-constant.txt) · [Sharper estimates](explicit-cost.md) · [Tail estimates](tail-cost.md) · [Exact failure tests](exception-audit.md) · [Descent through 678](twist-exclusion.md)

The target is a new prime of odd multiplicity at every index above 30, for coprime nonzero integer coefficients with nontorsion root ratio. The stronger target asks for multiplicity exactly one. **Both remain open.** The previous [finite-exceptions theorem](granville-proof.md) covers both. This follow-up bounds both the index and the coefficients in terms of one fixed height inequality, finds explicit numerical targets and extends the independent square-class calculation.

A [subsequent proof draft](effective-tail.md) pursues an explicit uniform tail by constructing the weaker height inequality needed here directly. Its complete verification remains open.

## What has to be made effective

Let $g=\alpha/\beta$, $h=h(g)$, $n=mk$, $B=\mathbb Q(\zeta_m)$, $K=B(\alpha)$, and $x=g^k/\zeta_m$. Use the [normalizations](granville-proof.md#why-one-root-is-enough) of the original argument. We seek upper bounds on the constant in
$$
 kh \le (1+\varepsilon)\left(R_K(x)+T(K/B)\right)
     + C [B:\mathbb Q]^u(1+\delta_B).
$$

The [upstream theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean) provides existence with relative degree bound **two** in all the applications here. Its general statement and the [extraction of constants](explicit-cost.md#the-input-and-its-limits) provide no numerical value. The following rows use different parameters or different sets of triples. Their constants are not interchangeable.

| Scope | Height input | Consequence | Verification |
|---|---|---|---|
| All indices above 30 | Any valid $C$, $\varepsilon=1/128$, $u=1/8$ | Joint box below | Lean 4.34.1 |
| All indices above 30 | $C=8$, $\varepsilon=1/23$, $u=1/8$ | No multiplicity-one failure | Conditional paper argument and exact computation |
| All indices from 607 | $C=256$, $\varepsilon=1/23$, $u=1/8$ | No odd-multiplicity failure in the tail | Conditional paper argument and exact computation |
| Two bases for every odd squarefree $N\ge679$ | $C=640$, $\varepsilon=1/23$, $u=1/8$ | No odd-multiplicity failure on these supports | Conditional paper argument and exact computation |

For each numerical row the inequality is required only on the indicated splits, and one primitive root for each triple suffices. The exact computations give unconditional exclusions within their regions. They cannot validate the height inputs. The last row would suffice for the full odd-multiplicity conjecture together with the computer-assisted descent drafts through 678.

## The formal bound

Previously the coefficient argument used a second constant whose parameters depended on the unknown index threshold. Now we remove the Lucas root from the base field. [CyclotomicBase.lean](CyclotomicBase.lean) constructs $B$ inside the same $K$ used in the local calculations. The span by $\zeta^i$ and $\alpha\zeta^i$ gives $[K:B]\le2$, even if the fields intersect. A separate spanning argument with the auxiliary root zero gives $[B:\mathbb Q]\le2m$ and $\delta_B\le2\log(2m)$. Thus the base field cost is independent of $h$. [ChargeBound.lean](ChargeBound.lean) bounds the relative charge by $\delta_K\le2\log(2m)+2h$ using divisibility of ramification indices.

Let $L$ list the primes of $k$ not dividing $m$ and $s=\sum_{p\in L} k/p$. [BalancedSplit.lean](BalancedSplit.lean) proves for every $n>30$ that we can arrange
$$
 m\le9k,\qquad 33(s+10)\le32k,\qquad 2^{|L|}\le k.
$$
First leave the largest half of the distinct primes, rounding up, in $L$. Their smallest member is at least $3|L|/2$ by the spacing of odd primes. Thus $3s\le2k$ and $m\le k$. This suffices for $k\ge33$. Otherwise $n\le1024$ and we switch to [BoxSplit.lean](BoxSplit.lean). That construction gives $s+11\le k$ and $3s\le2k$ for the new split. Since $k\ge11$, also $m\le9k$.

Under failure, the [unrounded local bound](Discard.lean) gives
$$
 2R_K(x)\le(k+s+6)h+2\log(2n)+(|L|+3)\log2.
$$
With $z=k^{1/8}$, the [cost calculation](FixedCost.lean) and the charge estimate give
$$
 2(R_K+T)\le \tfrac{65}{33}kh+69z,\qquad
 [B:\mathbb Q]^{1/8}(1+\delta_B)\le38z^2.
$$
The strict gap $2-(129/128)(65/33)=21/1408$ implies $k^{3/4}h\le5200(C+1)$. Since $h\ge1/3$ and $n\le9k^2$, the theorem `Granville.single_box` proves
$$
 n^3\le729(15600(C+1))^8,\quad
 |P|\le2\exp(5200(C+1)),\quad |Q|\le\exp(10400(C+1)).
$$
Theorem `Granville.uniform_box` uses the upstream proof to obtain the single existential $C$. The [sharper paper argument](explicit-cost.md) gives a much better power of $C$ for a different epsilon. The unconditional Lean result supplies a formula into which a valid upper bound can be substituted. It does not compute such a bound.

## Multiplicity one under the eight-unit hypothesis

The [original enumeration](explicit-cost.md#the-numerical-certificate) verifies odd multiplicity in 2,680,480 triples with positive $P$. For the stronger test we retain the actual height constraints. Given the upper bound $H$ for each index, let $U$ be a rigorous upper enclosure of $e^H$ rounded up on a grid of spacing $1/1024$. Use the same outer box and retain $P\le2U$ and $P U\le U^2+Q$. These follow by evaluating the characteristic polynomial at $U$, including for nonreal roots.

[The checker](simple-cost.py) computes the recurrence quotient from [ExceptionAudit.lean](ExceptionAudit.lean) and strips all index primes. Every remaining prime has reduced order $n$ and is $\pm1\bmod n$. Suppose none has exponent one. After removing any primes already known to have repeated exponent, a residual $R$ that is neither a square nor a cube must have at least five prime factors with repetition. This forces a prime at most $R^{1/5}$. The program chooses $b=\lceil \operatorname{bitlength}(R)/5\rceil$ and tests the full list of possible primes below $2^b$ by gcd with their squarefree product. If the gcd is $D>1$, then $\gcd(D,R/D)<D$ proves at least one is simple. Otherwise it removes the known repeated primes and repeats. A square or cube would stop the certificate for inspection.

There are [1,335,540 triples](simple-cost.txt) in these regions. The small-prime test supplies 877,560 successes and the fifth-power argument gives the other 457,980. The height bound (3) was derived under failure of simplicity, so this stronger check makes the same conditional implication valid for simplicity as well.

## The remaining supports

The [independent calculation](twist-exclusion.md) gives a computer-assisted extension of the proposed range through 678. Its global descent and the earlier base cases still require independent review. The [sampling argument](../sieve/index-reduction.md) reduces a larger index with squarefree odd support $N$ to $N$ for an odd index and $2N$ for an even one. The stride divides the powers already represented in the base. A witness in the sampled sequence has full order in the original sequence, and its exponent is unchanged because it misses the stride term. For the very small supports with base below 31, use the earlier [individual bases](../sieve/count_bases.py).

It therefore suffices to take $N\ge679$ and treat just these two bases. The estimate and computations below start at 651 so that the new cubic comparison is optional for this implication. The [tail proof](tail-cost.md) works with **640** in place of 256 after the following changes.

1. Use $m=\gcd(n,2)$ below $4\cdot10^6$. For larger $n$ use the reciprocal split, which forces $k>300000$ because $3(300000)^{13/12}<4\cdot10^6$. At $k=300000$, $M<9$, so the right side of (4) is below $(23/12)640(3/2)4+18<7380$, less than $300000/27$. The decreasing ratio excludes the whole range.
2. In the first range $k=N<4\cdot10^6$ has at most six odd prime factors. The first seven have product 4,849,845. For $k\ge20000$ inequality (5) is impossible. Its left side exceeds $0.275k/3\ge1833$ and its right side is below $(23/12)640+4+1+32\cdot17<1776$.
3. For $651\le k<20000$, [support-cost.py](support-cost.py) runs the same exact polynomial and congruence procedure. The [results](support-cost.txt) cover 2,268,810 triples in 3,463 index-specific regions with no odd-multiplicity failure. A [separate GMP computation](support-cost-cross.txt) checks the entire same list by the exact LCM criterion, independently of the modular exclusions. These regions overlap the other checks and their counts should not be added.

## Allowing a twelfth power of the base degree

There is a common alternative height hypothesis for the two goals. Use $m=\gcd(n,2)$ up to $n<10^{18}$ and the [reciprocal split](explicit-cost.md#choosing-few-primes-for-the-base-field) thereafter. On the relevant triples it suffices to have
$$
 kh\le \frac{24}{23}(R_K(x)+T(K/B))+C[B:\mathbb Q]^{12}(1+\delta_B).
$$
The two sufficient targets are still **8** for simplicity at every $n>30$, or **640** for odd multiplicity at just $N,2N$ for odd squarefree $N\ge679$ combined with the descent drafts. This greatly increases the allowed cost at high degree. The low-degree numerical estimate is still open. The split is part of each hypothesis, so the old and new hypotheses concern different triples.

**Rational base.** The old-contact argument in [(5)](tail-cost.md#counting-old-contacts-once) needs only failure of simplicity, since it counts simple contacts. Below $k=5005$ the first certificate applies for $C=8$ as the first four odd primes have reciprocal sum below $4/5$ and the first five have product above $5005$. Below $k=20000$ the support calculation applies for $C=640$. For larger $k$ in the rational-base range, use the following table. The end of each interval is excluded.

| $k$ | $C$ at most | At most $t$ odd primes | Lower bound $r$ on $\varphi(n)/k$ | Upper bound $l$ on $\log(4k)$ |
|---|---:|---:|---:|---:|
| $5005$ to $20000$ | 8 | 5 | 0.36 | 12 |
| $20000$ to $4000000$ | 640 | 6 | 0.36 | 17 |
| $4000000$ to $10^7$ | 640 | 7 | 0.32 | 18 |
| $10^7$ to $10^{18}$ | 640 | 14 | 0.27 | 43 |

For the left endpoint $a$ of each row the [integer and rational checks](degree-cost.py) verify
$$
 ((r-1/12)a-6)/3 > (23/12)C+4+1+2^{t-1}l.
$$
This contradicts (5) by the same circle bound on the old polynomial. The bounds on $t,r$ follow from products of consecutive odd primes starting at three.

**Higher indices.** Write $d=\varphi(m)$. The reciprocal split and [(3)](explicit-cost.md#the-failure-inequality) force
$$
 k/27 < 1227\,d^{12}(1+\log m)+\log(8km).
$$
For fixed upper bounds on $m,d$ the right side divided by $k$ decreases. If $m\le30$ for a last added prime at most five, or no added prime, then $d\le8$ since $m\mid30$ and $k\ge10^{18}/30$. If the last prime is 7 or 11, we have $m\mid2310$, $d\le480$ and $k\ge10^{42}$ by the lower products of the next 25 or 48 primes respectively. Both lower endpoints already contradict the displayed inequality, as [checked here](degree-cost.txt).

For a last prime $p\ge13$, let $j=\pi(p)$. We have $k\ge k_0=p^{12j}$ and $m\le p^j$. In fact $d\le p^{j-2}$ since the first six primes contribute at most $5760<13^4$ to the totient. At $k_0$, use $1+\log m\le p^2$ and $\log(8k_0m)\le14p^2$. Each of the two terms on the right is less than $k_0/54$ by $54\cdot1227<p^{22}$ and $54\cdot14<p^{70}$. This excludes the final range.

## Reproduction

Run [the main Lean script](granville-proof.md#reproduction) in full mode. It now checks four additional modules. The [exact equivalences](exception-audit.md) use their own Lean 4.24.0 script. The numerical scripts require Python 3.10 or later with assertions enabled. The second support check uses GMP and C++17 to test every residual directly by LCM and integer square root.

~~~sh
sh exception-audit.sh
python3 explicit-cost.py
python3 explicit-cost-cross.py
python3 simple-cost.py
python3 degree-cost.py
python3 tail-cost.py
python3 tail-cost-cross.py
python3 support-cost.py
g++ -O3 -std=c++17 support-cost-cross.cpp -lgmpxx -lgmp -o /tmp/support-cross
python3 support-cost-rows.py | /tmp/support-cross
~~~

[Second support check](support-cost-cross.txt) · [Independent descent reproduction](twist-exclusion.md#6-coverage-and-reproducibility)
