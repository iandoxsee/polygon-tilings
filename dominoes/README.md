# Domino tilings of rectangles and cylinders

**[Weighted rectangles and odd cylinders](../working-notes/response/weighted.pdf)** · [A guide to the new results and figures](../working-notes/response/patterns.md) · [Literature review](../working-notes/response/literature.md). The proposed classification now includes all powers of 2, 3 and 5 combined in the width plus one.

**[From counts to fluctuations](../working-notes/response/README.md)** · [Physics and recurrence draft](../working-notes/response/response.pdf). At width 13, how do 112 terms become 224 when we count all the vertical dominoes? What changes if vertical dominoes have lower energy?

![Distribution of vertical domino counts at three weights](../working-notes/response/strip.svg)

**Pell research.** The [primitive Pell squares repository](https://github.com/iandoxsee/primitive-pell-squares) now hosts the [current paper](https://github.com/iandoxsee/primitive-pell-squares/blob/main/primitive-pell-squares.pdf), its source, verification programs and internal audit. Earlier Pell notes remain here for stable links.

**Research drafts for independent review.** How many earlier counts determine the next one? For width 13 the classical formula has 128 terms. Combining terms with the same rate of growth leaves 112. Guo and Tao already gave this example. The central question is whether their four proposed primitive identities account for every coincidence.

![The tests for repeated terms at four sample widths](widths.svg)

[Beginner’s guide](../WALKTHROUGH.md) · [Manuscript PDF](manuscript.pdf) · [Text](manuscript.md) · [Replay all ten computations](check-manuscript.py) · [Prior work](priority.md) · [Adversarial review](audit.md)

**Two distinct questions.** The [all-width recurrence proposal](all-widths.md) uses a fixed finite list of orders. It does not assume the general Pell square conjecture. The [irreducibility problem](stanley-density.md) has a separate proof and its exact density remains open.

## Width classification and review

[Offline width lookup](https://github.com/iandoxsee/polygon-tilings/raw/refs/heads/main/dominoes/width-lookup.html) · [Classification](sign-classification.md) · [Table](sign-families.tsv) · [Reviewer guide](reviewer.md) · [Offline review ZIP](https://github.com/iandoxsee/polygon-tilings/raw/refs/heads/main/dominoes/recurrence-review.zip)

~~~text
Width + 1 divisible by 7 or 30?    yes → reducible
                 no
Width + 1 in the 199 families?     yes → two equal-degree factors
                 no
             irreducible
~~~

This proposed rule covers widths 1 through 4,294,967,294. The [sign estimate](sign-density.md) treats larger widths and gives a way to reduce the square-relation test. The [density interval](sign-bound.md) would put the limiting percentage between 82.857125% and 82.857143% if 7 and 30 are the only ordinary Pell-square exceptions. The bound on the extra obstruction alone requires no such conjecture.

## Integrated manuscript and extensions

~~~text
Width 6       8 choices   →    8 distinct roots   →    4 rational factors
Width 9      32 choices   →   32 distinct roots   →    1 rational factor
Width 13    128 choices   →  112 distinct roots   →    3 distinct factors
~~~

* [Minimum recurrences](manuscript.md) integrates the lift and all finite tests. Run `python3 dominoes/check-manuscript.py` from the repository root with Node.js and GNU C++17. See the [internal audit](audit.md) and [expected output](manuscript-output.json). To rebuild the PDF, run `python3 typeset.py` inside this directory with Pandoc and XeLaTeX.
* [Irreducibility via square relations](label-orbits.md) gives two exact tests at a given width without assuming a Pell conjecture. The two tests agree through width 63. Direct rational factorization covers widths 1 through 14.
* [Lucas and Paley](lucas-paley.md) extends the prime search to eight sequences and uses the Burgess bound for a sharper estimate. The diagram counts pairs of sequence and prime with rank above two.

~~~text
8 sequences × 50,817,342 primes   →   15 candidates   →   0 after cycling
~~~

## New research drafts

| Question | Proposed answer | Checks and dependencies |
|---|---|---|
| What happens at arbitrary mixed indices? | [The extra square class is excluded for every largest prime below $2^{32}$](paley-sieve.md) | [Rank argument](paley-rank.md), [direct sieve](paley-sieve.cpp), [segmented sieve](paley-segments.cpp), [cycle check](paley-rank.py) |
| What if $q$ is much larger than $p$ at index $p^2q$? | [Upper bound of order $p^2$ on $\log q$ for a square](pell-radical.md) | [Exact products](pell-radical.py) and the logarithmic estimate |
| What if we test every power on the same prime tuple? | [At most $O_t(X^{t-0.3}\log X)$ exceptions](lucas-corners.md) among ordered tuples of $t$ distinct primes up to $X$, for fixed $t$ | [Cancellation checks](lucas-corners.py), character sums and trace cutoff |
| Can we sharpen the bound for large divisors? | [Internal audit and proposed exponent $1/1000$](lucas-audit.md) for Lucas and Pell | Geometric valuations and an exponential moment |
| Does the Pell density argument generalize? | [Lucas and Lehmer sequences](lucas-density.md), including Fibonacci, for powers growing up to any fixed power of the logarithm | [Local checks](lucas-check.py), character sums and the divisor estimate |
| How far apart can the levels be? | [All differences through ten](pell-levels.md) for distinct primes above 7 with arbitrary positive exponents | [Verifier](pell-levels.py), [counts](pell-levels-counts.txt), [local check](pell-levels-local.py) |
| How can I review the consolidated proof? | [Manuscript](pell-manuscript.md) · [PDF](pell-manuscript.pdf) · [Prior results](pell-literature.md) | [Audit and replay](pell-audit.md) |
| Which primitive Pell factors are squares? | [Proposed classification at every index](pell-classification.md) · [Short pair proof](pell-pair-short.md) | [Replay the finite checks](check-pell-classification.py) |
| Can any pair of primes give a square? | [Proposed proof at every pair and all exponents](pell-bridge.md) and [eta obstruction](pell-doubling.md) | [Five equations](pell-bridge.py) · [Path comparisons](pell-doubling.py) |
| What about odd indices with more primes? | [All odd indices with at least three prime divisors](pell-many.md) | [Divisor and sign checks](pell-many.py) |
| Can two different associated Pell terms give a square product? | [Proposed classification for all positive indices](pell-companion.md) | [Lifting check](pell-companion.py) |
| What if one of two primes is 2? | [All positive exponents](pell-two.md) and a broader associated Pell quotient | [Finite verification](pell-two.py) · [Audit](pell-two-audit.md) |
| What would settle all pairs of odd primes? | [Sign-list symmetries](pell-symmetry.md) remove the exponents from a necessary condition. The remaining one-prime conjecture is open | [Scaling proof and experiments](pell-symmetry.py) |
| Can we compute the signs by counting? | [Floor sums and half-circles](pell-floors.md) | [Proof verification](pell-floors.py) |
| What would an extra symmetry require? | [A large deficiency in circular-unit signatures](pell-rank.md) | [Rank checks](pell-rank.py) |
| Do the signs arise from a modular form? | [A level-32 period formula](pell-periods.md) | [Exact comparison](pell-periods.py) |
| Can we test a multiplier by counting crossings? | [Dedekind sums and twisted values](pell-dedekind.md) | [Checks](pell-dedekind.py) |
| Could one sign be missing? | [Both signs occur at all primes above seven](pell-both.md) | [Witness search](pell-both.py) |
| Can short cycles preserve the signs? | [Three-cycle and four-cycle obstructions](pell-three.md) | [Counting identities](pell-dedekind.md) |
| What if both cubes are 1 up to sign at the other prime? | [Two-way cubic obstruction](pell-cubic.md) at all exponents | [Residue and sign checks](pell-cubic.py) |
| Which larger primes rule out all smaller partners by a doubling test? | [Reciprocal roots and a Fourier argument](pell-reciprocal.md) | [Estimates and examples](pell-reciprocal.py) |
| How restricted is a one-prime symmetry? | [Sum-free condition](pell-sumfree.md) · [Joint rank bound](pell-joint.md) · [Reciprocal projection](pell-projection.md) · [Order three](pell-triples.md) · [Odd subgroups](pell-edge.md) | [Constants](pell-projection.py) · [Triples](pell-triples.py) · [Subgroups](pell-edge.py) |
| Can the weight grow without bound? | [One more than a power of two](pell-weights.md) covers odd indices and their doubles, including some pairs at arbitrary level differences | [Optional checks](pell-weights.py) |
| What would a further square require? | [Modulo seven](pell-seven.md) forces 49 or a prime congruent to ±1 modulo 7 to divide the index | [Standalone verification](pell-seven.py) |
| Can the number of primes grow arbitrarily? | [Two signs modulo 13](pell-thirteen.md) cover an infinite family with restricted residues | [Short verification](pell-thirteen.py) |
| What about unequal powers of two and more primes? | [Eight positions](pell-eight.md) cover families with two to five distinct odd primes, also at twice those indices | [Python calculator](pell-eight.py) and [GMP replay](pell-eight-replay.cpp) |
| Can we handle prime pairs at arbitrary distances? | [Matching powers of two](pell-matched.md) at the neighbors of the primes exclude ordinary squares for all positive exponents | [24 signs and five modular tests](pell-matched.py) |
| What about twin primes with any positive exponents? | [Proposed exclusion without a size bound](pell-twin-symbol.md), with a prime outside the index to odd valuation | [Python](pell-twin-symbol.py), [GMP replay](pell-twin-replay.cpp), earlier [midpoint](pell-twins.md) and [powers](pell-twins-powers.md) tests |
| What if the two neighbors are composite? | [Nonsquare Pell quotient](pell-twin-symbol.md) for all odd neighbors at least 3 | Gaussian factors and quadratic reciprocity in the eighth cyclotomic field |
| Are squares finite on restricted prime sets beyond Pell? | [Real Lucas sequences with unit root product in absolute value](lucas-units.md), including Fibonacci | [Trace comparison](lucas-units-test.py), logarithmic bounds and a differential operator |
| What about large repeated prime factors? | [Quadratic bound](pell-next.md), including nonsquareness for $p q^3$ with $q\ge10001$ and $p$ a different odd prime | [Paired trace checks](pell-next-test.py) |
| Which [primitive Pell factors](pell-result.md) are squares? | Only indices 7 and 30 in the finite range through $2^{32}-1$ and in the family $ap^b$ for $1\le a\le100$ | [First exponent](pell-prime.md), [second exponent](pell-second.md), [32-bit check](pell-32.cpp) |
| Can two primes with arbitrary exponents give a Pell square? | [Larger prime above $10^{90}$](pell-pair-powers.md). An outside prime of odd valuation for gaps 4 through 230 at every size | [Verifier](pell-pair-powers.cpp), [earlier first-power test](pell-pairs.md) and a finite-field bound |
| Can extra factors of two rule out squares? | [Sum-of-divisors bound](pell-shifts.md), including $8p^2q$ for primes $p>q\ge10001$ | [Exact coefficient checks](pell-shifts-test.py) |
| What if both primes vary? | A [power saving for pairs](pell-box.md), including comparable primes | [Local checker](pell-box-test.py), character sums and an estimate for boxes of primes |
| How common are exceptions among all integers? | [Density zero](pell-tail.md) for the exceptional Pell indices, with control of their large multiples | A gap between prime factors, then the box estimate |
| How common is irreducibility at arbitrary widths? | [A positive density at most 29/35](stanley-density.md) | The Pell estimate and an argument on the Galois action |
| What if [one prime is unrestricted](pell-support.md)? | For a fixed finite prime set plus one varying prime, the possible squares form an effectively bounded set | A coefficient estimate and the bounded-field argument. No all-index conclusion |
| Does a [change in weight](local-two.md) remove all coincidences? | Yes for squared weights equal to [two](local-two-more.md) or [four](local-two.md) times a ratio of odd integers | Local arithmetic at 2 and [three factors](three-factors.md) |
| What holds at other rational domino weights besides one? | A collision must differ at six or more positions | [Four factors](four-factors.md) and [five factors](five-weights.md) |
| What about rooted forests? | Full order through width five at every positive rational weight | [Four](forest-four.md) and [five](forest-five.md) positions, with explicit finite tests |

The [walkthrough](../WALKTHROUGH.md#10-repetitions-in-domino-formulas) explains the examples. The [review checklist](review-sprint.md) separates the arguments that most need outside scrutiny from the calculations that can be rerun. These are Astra-assisted research drafts with no claim of publication priority.

## Follow-up investigations

* [Five three-factor identities](three-factors.md) for rational squared weights, with a separate [finite rational-weight check](ratios.js).
* [A criterion for irreducibility](irreducibility.md) using a norm test that allows ramification at primes in the board parameter. The [earlier check](pell-sweep.js) through ten million has been extended by the [segmented calculation](pell-32.cpp).
* [Grid spanning trees and perfect mazes](grid-trees.md). At 15 rows the alternating signs leave 10,240 terms. The individual checks at 7 and 15 rows are independent of Theorem A. The proposed uniform formula uses it.
* [Rooted forests and a general quadratic equation](curves.md). A separate argument gives a proposed periodicity theorem for fixed algebraic parameters. The exceptional parameters are dense, even though each fixed width has just finitely many. This uses the sparse coefficient argument of the weighted note, independently of Theorem A.
* [Cylinders, Möbius strips, tori and Klein bottles](surfaces.md). General minimum orders for even lengths use Theorem A. The note gives a transfer argument, multiplicities, and [product checks](surface-products.js) at exceptional widths using only known identities.
* [Straight trominoes](bars.md). Exact finite recurrence certificates through 12 rows. This calculation uses a separate transfer graph.

These follow-ups are working notes developed with extensive use of Astra. They are outside the frozen manuscript snapshot below. We have not established priority for the extensions. Each companion JavaScript file runs directly under Node.js 18 or newer without installing packages.

## Initial research package

[Browse the frozen version](https://github.com/iandoxsee/polygon-tilings/tree/14723c248d4bf6a1ed19af87a0afdd4997a4190f/dominoes) or [download its repository ZIP](https://github.com/iandoxsee/polygon-tilings/archive/14723c248d4bf6a1ed19af87a0afdd4997a4190f.zip). This version includes the corrections from the internal audit. Ian Doxsee used Astra extensively for the mathematical arguments, program design, experiments, review and writing. No external verification, formal proof or priority claim is implied.

| Question | Start here | Dependency |
|---|---|---|
| Why does each distinct base contribute one to the order? | [Rectangle formula](stanley.md) | Classical enumeration and positive coefficients |
| Which identities are possible? | [Theorem A](manuscript.md) and [proof guide](all-widths.md) | Finite reduction and two large arithmetic checks |
| Why are these checks exhaustive? | [Lift](lift.md) → [317](lift317.md) → [97](lift97.md) → [53](lift53.md) | Integral coefficients, bounds and finite searches |
| What about powers and odd cylinders? | [Theorems B and C](manuscript.md) | Theorem A |
| What about all boundary states and even cylinders? | [Transfer matrix](spectrum.md) | General unweighted formulas use Theorem A |
| Which results stand separately? | [Weighted dominoes](weights.md) | A different bound without the large finite sweeps |

### Reproduce the checks

From the repository root, use Node.js 18 or newer with no packages. Start with direct board counts and finite-field ranks. At width 6 the ordinary order is 8 and the order for ordered pairs of tilings is 26. At width 11 the weights 1 and √5 give orders 64 and 56.

```sh
node dominoes/moments.js
node dominoes/extensions.js
```

Then follow [the full proof checklist](all-widths.md#reproduce-the-computation) and [alternative slot implementations](audit.md#different-implementations-of-the-slot-searches). The two divisor programs each need to certify 247,726,076 orders and 6,093 extra multipliers. Their witness primes can differ. Agreement tests the arithmetic. The key human review task is the reduction from an arbitrary identity to this finite list. The [earlier six-prime result](all-widths.md#a-separate-six-prime-result) uses a weaker bound and remains separately testable.

### Earlier work

The [density notes](density.md), [fixed prime counts](four-primes.md) and [future formalization plan](lean-plan.md) document intermediate questions. The original prime-power note below is retained for its norm calculation and for links to its individual sections.

---

# Simple roots at prime powers and two mixed families

Write $n=k+1$ for domino tilings of rectangles of width $k$. Use Stanley's **explicit** polynomial $Q_k$, before cancellation. [Guo and Tao, Lemma 3 and Theorems 4 and 6](https://arxiv.org/abs/2605.28195v1) give the root criterion, exhibit repeated roots for $14\mid n$ or $30\mid n$, and give a proof of Lagarias's irreducibility result for odd primes other than seven. Their Conjecture 10 predicts these are the only two divisibility conditions giving repetitions.

**Proposed theorem.** For $n\ge2$, $Q_{n-1}$ has simple roots in each of the following cases.

* $n$ is any prime power.
* $n=2^a3^b$ or $2^a5^b$ for nonnegative integers $a,b$.

For an odd prime power $n=p^b$ with $p\ne7$, the same argument gives irreducibility over the rationals. The main extra estimate below concerns the Sylvester–Pell factors at higher odd prime powers.

## 1. A way to remove indices

For $1\le j<n/2$ set

$$
c_j=\cos(j\pi/n)+\sqrt{1+\cos^2(j\pi/n)},\qquad
d_j=6+\zeta_n^j+\zeta_n^{-j},
$$

where $\zeta_m=\exp(2\pi i/m)$. A repeated root requires $\prod c_j^{e_j}=1$ with a nonzero vector of exponents in $\{-1,0,1\}$. When $n$ is odd the number of nonzero entries must also be even, by Lemma 3 of the cited paper.

Put $K=\mathbb Q(\zeta_{2n})$. Call $j$ isolated if some prime ideal of $K$ has odd valuation on $d_j$ and zero valuation on every other $d_i$. Then the square class of $d_j$ lies outside the span of the others. By elementary multiquadratic theory we may change just the sign of $\sqrt{d_j}$ over $K$ while fixing all other radicals. Indeed adjoining independent square classes gives independent sign choices, and one can take a basis of the other classes first. Since $c_j=\cos(j\pi/n)+\sqrt{d_j}/2$, this replaces $c_j$ by $-1/c_j$. Comparing the absolute values in the two identities forces $e_j=0$ since $c_j>1$.

Write $m=n/\gcd(n,j)>2$. Define

$$
\alpha=1+\sqrt2,\quad \beta=1-\sqrt2,\quad
X_v=(\alpha^v+\beta^v)/2,\quad P_v=(\alpha^v-\beta^v)/(2\sqrt2).
$$

These are integers with $X_v^2-2P_v^2=(-1)^v$. The norm of $d_j$ from the real cyclotomic field of order $m$ is

$$
L_m=\prod_{r\mid m} P_r^{\mu(m/r)}.
$$

Indeed pair primitive roots $z,z^{-1}$ in the product of $\alpha-\beta z$. A pair contributes $6+z+z^{-1}$. The product over all $m$th roots except 1 gives $P_m$, so Möbius inversion gives the formula, with $L_2=2$.

**Isolation test.** It suffices that $L_m$ have a prime factor $\ell\nmid 2n$ to an odd power. The norm gives a prime ideal of odd valuation in the real field. Extension to $K$ preserves this valuation by cyclotomic unramifiedness. Modulo such a prime, $\zeta_n$ still has exact order $n$ since $x^n-1$ has distinct roots in the residue field. Equality of $z+z^{-1}$ and $w+w^{-1}$ implies $w=z$ or $z^{-1}$. Thus two distinct indices in the indicated half-range cannot both vanish there.

## 2. A nonsquare estimate for every higher odd prime power

Let $m=p^b$ with $p$ odd prime. Here $L_m=P_m/P_{m/p}$ is odd and prime to $p$. Odd-index Pell numbers are odd, and reducing the defining formula modulo $p$ gives $P_{p^b}\equiv 8^{(p^b-1)/2}\pmod p$ by Frobenius. For $b=1$, the only square is $P_7=169$, by Ljunggren's theorem on $x^2+1=2y^4$ as used in Guo–Tao, Theorem 6.

Suppose $b\ge2$, put $v=p^{b-1}$ and $x=X_v$. For $p=3$ we get $L_m=4x^2+1$, strictly between consecutive squares. For $p=7$ we get

$$
L_m=(8x^3+5x)^2-x^2+1.
$$

Since $x>1$, this too lies strictly between consecutive squares. Both formulas follow by dividing the difference of powers, using $\alpha^v\beta^v=-1$.

For all remaining $p\ge5$ put $t=\alpha^v$, $h=(p-1)/2$, $J=\lfloor h/2\rfloor$, and $b_i=(-1)^i\binom{2i}{i}/4^i$. Then

$$
\sqrt{L_m}=t^h(1+t^{-2p})^{1/2}(1+t^{-2})^{-1/2}.
$$

Truncate the binomial series at $J$ and complete each positive power to its integral trace. That is, replace $t^r$ by $T_r=t^r+(-1)^rt^{-r}=2X_{vr}$ for $r>0$, and use $T_0=1$. Set

$$
A=\sum_{i=0}^J b_i T_{h-2i}.
$$

The error from dropping the numerator factor is at most $t^{h-2p}/2$. The alternating series remainder is at most $t^{h-2J-2}\le 1/t$. The added conjugates have total absolute value at most $t^{-1}/(1-t^{-2})$. Thus

$$
|\sqrt{L_m}-A|<4/t<4^{-J}.
$$

For the last inequality use $4\cdot 4^J\le4\cdot 2^{(p-1)/2}< (1+\sqrt2)^p\le t$ for $p\ge5$.

Now $A$ is a **nonintegral** multiple of $4^{-J}$. To see this, write $\nu_2$ for the exponent of 2. The adjacent coefficient ratio gives $\nu_2(b_i)-\nu_2(b_{i-1})=-1-\nu_2(i)$. Every positive trace has valuation one because all $X_r$ are odd. Thus the last summand has uniquely lowest valuation. For even $h$, it is negative since $J\ge1$ and the constant has trace convention $T_0=1$. For odd $h$, we have $J\ge2$ because the cases 3 and 7 were handled separately, so the valuation remains negative even after adding one. This proves the assertion about $A$. Its distance to any integer is at least $4^{-J}$, ruling out a square.

For $n=p^b$ all indices are now isolated except possibly those with $m=7$. In that case only $j=n/7,2n/7,3n/7$ remain. Even support would require exactly two. Their $c_j$ values are distinct and greater than one, so this is impossible. For $p\ne7$ all the square classes are independent, and the sign changes act transitively on the distinct roots as in Guo–Tao, Theorem 6. This yields the stated irreducibility.

## 3. The factors at powers of two

For $m=2^s\ge4$ one has $L_m=2X_{m/2}$. At $m=4$ the odd part is 3. For $m\ge8$ the odd part is $4P_{m/4}^2+1$, a nonsquare by comparison with $(2P_{m/4}+1)^2$. Moreover $X_4=17$ is 2 modulo both 3 and 5. Doubling the index applies $x\mapsto 2x^2-1$, which sends the residue 2 to 1 modulo 3 and fixes 1 thereafter. It fixes 2 modulo 5. Both residues stay nonzero. Thus all such conductors pass the isolation test for both mixed families, except possibly $m=4$ when $3\mid n$.

## 4. The mixed conductors

Let $m=2^s p^b$, $s,b\ge1$, $p=3$ or $5$. Put $v=m/(2p)$, $\epsilon=(-1)^v$ and $x=X_v$. Cancelling in the norm formula gives $L_m=X_{pv}/X_v$. These odd numbers are as follows.

| $p$ | $L_m$ | Integer immediately below its square root for $\epsilon=1$ | For $\epsilon=-1$ |
|---|---|---|---|
| 3 | $4x^2-3\epsilon$ | $2x-1$ | $2x$ |
| 5 | $16x^4-20\epsilon x^2+5$ | $4x^2-3$ | $4x^2+2$ |

Squaring each bound and its successor gives strict inequalities, using $x\ge3$ for even $v$. Frobenius gives $x\equiv X_{2^{s-1}}\pmod p$. This sequence begins $1,3,17,577$. From 577 onward it stays 1 modulo 3 and 2 modulo 5. For $p=5$ the factor is therefore prime to 5. For $p=3$ the only issue is $s=2$, where $3\mid x$ and $\epsilon=1$. Here

$$
L_m=3\big(12(x/3)^2-1\big).
$$

The second factor is odd, prime to 3 and a nonsquare since it is 2 modulo 3. Hence every mixed conductor passes the test. The pure odd conductors were handled in Section 2. At most the one index $j=n/4$ remains, which cannot give a relation by itself. This completes the proof.

## What the program checks

Run `python3 check.py` here. It computes primitive factors by integer division from the Pell recurrence and checks the isolation test and exceptional indices for the stated families through $n=3000$. For this test one simply strips all prime factors of $2n$ and asks if the remaining cofactor is a square. The universal estimates and field argument above are separate mathematical steps.

For all widths k ≤ 2,999 see the [separate square-class calculation](finite.md). This optional test needs SymPy. It uses every conductor in range, including those outside the infinite families.
