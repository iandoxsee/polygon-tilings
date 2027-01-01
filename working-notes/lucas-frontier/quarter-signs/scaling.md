# Moving from 5 and 15 to arbitrary Lucas coefficients

The target is Granville’s eventual statement for each fixed nondegenerate pair of coprime nonzero integers. An index needs a prime outside the discriminant that appears for the first time and has odd valuation. The cutoff may depend on the pair.

## A sufficient general lemma

Use the notation of [Peeling](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/peeling.md). Let $T_d(x,u)$ be the upper-quarter floor difference, with all $x$ allowed and $u$ an odd positive unit modulo $d$. Write $\delta_r f(x)=f(rx)+f(x)$ in bits.

**Proposed target, open.** For each fixed finite set $S$ of odd primes, there is a bound $B(S)$ such that every odd squarefree $d>B(S)$ coprime to the primes in $S$ has
$$
             \delta_2\prod_{r\in S}\delta_r T_d(x,u)=1
$$
for some $x,u$. Even an ineffective bound would suffice. The dependence on $S$ matters. For a given $d$ one can choose a prime $r\equiv1\pmod d$, making $\delta_r$ kill the periodic word.

**Reduction.** Fix a pair in a coefficient class where failure implies vanishing of the common test for every dyadic valuation of the index. Write $n=2^a m$, $m$ odd, $d=\operatorname{rad}(m)$. The coefficient invariant $D$ is fixed, and $S$ consists of primes of $D$ missing from $d$. Failure at $m$ implies failure at $d$ by taking the arguments $(m/d)x$ and folding the interval. Units lift. Only finitely many $S$ arise. The proposed lemma bounds $d$ on all failures, so $\operatorname{rad}(n)\le2d$ is bounded too. The [fixed-support result](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/free-prime.md) then gives only finitely many failures, including odd parts 1 and 3. This reduction uses the project's written proofs. It gives an eventual result without needing explicit small exceptions for each $D$.

The invariant is the odd squarefree part of $Q$ for positive $Q$ in rows A and D of Peeling. In row B it is the odd squarefree part of $(-Q)(P^2/4-Q)$. In [the second splitting](audit-transfer.md) it is the odd squarefree part of $v(|P|+2v)$ when $Q=v^2$. Row C alone gives a restricted set of indices and does not justify an eventual count.

## A single rank target

Let $N=\varphi(d)/2$ and $b(d)$ be the dimension of the binary sign span including all lower levels in [All levels](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/all-levels.md). Its inequality implies that a missed test with $d>3$ forces
$$
  \left(\frac{2b(d)}N-1\right)\log(d-1)
          \le \log\left(4\prod_{r\in S} r\right).
$$
This follows from $t^k\equiv\pm1\pmod d\Rightarrow t^k\ge d-1$ for $t=4$ and the primes in $S$. Consequently divergence of the left hand side to positive infinity along odd squarefree $d$ would prove the proposed target for all finite $S$ simultaneously. A fixed proportional improvement over half is more than required. We have no general proof of divergence. A low rank is only a necessary condition for failure.

## Reach of the separate steps

[Scenario code](scaling_census.py) uses [the project census](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/census/README.md), [the earlier incremental count](census_extended.py), and sampling. It counts eligible signed pairs with both coefficients of absolute value at most 1,000. Run alongside [check_transfer.py](check_transfer.py) with Python 3.10 or later. Counts below use one cutoff per pair, with earlier results including draft proofs. Later rows are cumulative conditional projections, not verification of the hypotheses.

| Additional assumption or result | Added pairs | Cumulative pairs | Share |
|---|---:|---:|---:|
| Repository draft baseline | | 1,499,778 | 61.63% |
| Earlier additions for $D=1,3$ | 5,510 | 1,505,288 | 61.86% |
| [New test at 5](affine5.md) | 2,390 | 1,507,678 | 61.95% |
| If the remaining $D=15$ cases close | 2,110 | 1,509,788 | 62.04% |
| If also all single missing primes work eventually | 143,656 | 1,653,444 | 67.94% |
| If also all pairs of missing primes work eventually | 139,676 | 1,793,120 | 73.68% |
| If all fixed finite sets work eventually | 97,740 | 1,890,860 | 77.70% |

The denominator is 2,433,528. These are counts under the listed rules only. The sample is a way to compare research directions and gives no estimate for the truth of the conjecture. Even the last row leaves 396,766 real-root pairs with even $P$ and odd $Q$, 94,626 real-root pairs with $16\mid Q$ and 51,276 nonreal pairs outside the eventual results used here.

## Next experiments

1. Derive a criterion for an arbitrary single missing prime that implies an affine relation with nonvanishing extreme Fourier coefficients. Test it at 7 and 11. The [certificate at 5](affine5.md) is the model. There is no proof that these relations always exist.
2. Retain $S=\{3,5\}$ as a test of composition. The [conductor-eight calculation](q15-eight.md) uses extra arithmetic data. A proof confined to that calculation would leave the two [residual index classes](q15.md). Nonvanishing of two differences at a time does not imply simultaneous nonvanishing.
3. Study the rank inequality on levels where direct elimination resists. Separately extend the arithmetic reduction, starting with positive nonsquare $Q\equiv1\pmod4$ and $P\equiv2\pmod4$. The nonreal case loses the uniform real-sign comparison and needs separate ideas. The [all-supports approach](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/all-supports.md) includes nonreal roots but proves a density result and leaves potentially infinitely many exceptional supports.
