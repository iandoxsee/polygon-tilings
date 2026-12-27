# A proposed minimum recurrence order for every width

**Further work.** Read the [working manuscript](manuscript.md) for the proposed full integer relation lattice and its applications to powers and cylinders. The [adversarial review](audit.md) includes three additional implementations of the slot tests.

**Computer-assisted research draft for independent review.** Fix the width k≥1 of a rectangle. Count domino tilings as the length runs through **all** nonnegative integers. Put n=k+1 and M=2^ceil(k/2). We propose the following minimum order of a homogeneous linear recurrence with constant coefficients.

| What divides n? | Order | Classes in one period of 210 widths |
|---|---:|---:|
| Neither 14 nor 30 | M | 189 |
| 14 only | 7M/8 | 14 |
| 30 only | 3M/4 | 6 |
| Both | 21M/32 | 1 |

![Four example widths illustrating the two divisibility tests](widths.svg)

At width 13, for example, 128 terms in the classical formula combine into 112 different bases. This cancellation was [already known](priority.md). A repeated base shortens the calculation while leaving every tiling count unchanged.

The proposed result is a proof of the **primitive positive subset identities** in [Guo and Tao, Conjecture 9](https://arxiv.org/abs/2605.28195v1), and hence of their Conjecture 10 on repetitions in Stanley’s explicit polynomial. The four fractions follow from their prediction. Their Theorem 4 already supplies the repetitions. The issue addressed here is excluding every further source of coincidences. See the [priority review](priority.md) and [manuscript outline](manuscript-outline.md). We make no priority claim. The argument and code were developed with extensive use of Astra and require external review.

## How the pieces fit

```text
 any width k
     │   n = k+1
     ▼
 possible equality between two products
     │   cancel common choices
     ▼
 relation supported on fractions with denominators dividing gcd(n,B)
     │   one fixed B with 247,726,080 divisors
     ▼
 only seventh and thirtieth identities, including the shared third
     │   account for signs and count different products
     ▼
 189 + 14 + 6 + 1 classes of widths modulo 210
```

### 1. Convert a repetition into a relation

By the [rectangle product](stanley.md), each choice contributes a positive coefficient times a base raised to the length. Distinct bases give distinct poles, so counting them gives the recurrence order. Equal absolute bases give, after taking the positive square root of their ratio, a relation

    ∏ c(t)^e(t) = 1,    e(t) ∈ {−1,0,1},
    c(t) = cos(πt) + √(1+cos²(πt)),    t = j/n, 0 < t < 1/2.

We classify these relations before imposing the sign condition. The trivial relation has all exponents zero. A primitive nontrivial relation has no nonempty proper subrelation with the same signs.

### 2. Bound the denominators independently of k

The proof proceeds through the [uniform lift](lift.md), [determinant refinement](lift317.md), [direction search](lift97.md) and [new coefficient tests](lift53.md). They imply that every fraction with nonzero exponent has reduced denominator dividing

    B = 2^15 · 3^6 · 5^4 · 7^3 · 11^3 · 13^3 · 17^3
        · 19^2 · 23^2 · 29^2 · 31 · 37 · 41 · 43 · 47 · 53.

The key step is to work with the least common multiple of the denominators in a hypothetical relation, which can be much smaller than n. If an excessive prime power occurs, some index i is prime to its underlying prime. Square-class separation forces a square root of dᵢdⱼ in a cyclotomic field, with j different from i. The coefficient searches exclude that square root. The special treatment of first powers of primes is essential because the expansion there is not unique.

Consequently every relation already occurs at g=gcd(n,B), using the same fractions. Conversely every relation at g persists at n. This includes g=1,2 where the index set is empty.

### 3. Certify the finite list

Use the [norm criterion](orders.md#1-a-sufficient-hypothesis-on-n) at g. For every m dividing B other than 1,2,7,30 we certify that the [real cyclotomic norm](README.md#1-a-way-to-remove-indices) Lₘ has an odd prime factor outside m occurring to odd exponent. Orders 1 and 2 have no half-range indices. Orders 7 and 30 are handled separately. This is a finite test of a sufficient condition. We need no general theorem about squares of Sylvester–Pell factors.

Write r=rad(m), v=m/r, q the largest prime of r, and P the Pell sequence starting 0,1 with P(t+2)=2P(t+1)+P(t). For an odd auxiliary prime ℓ write χ for its quadratic character, with χ(0)=0. To exclude a square dLₘ, require a witness

    χ(d) ∏_{e dividing r} χ(P(ve)) = −1.

Indeed the norm formula has these same factors with exponents ±1. At a successful witness none vanish, and an inverse has the same character. The [prime-power argument](three-primes.md#a-finite-calculation) requires d=2 for powers of 2 and d=1 for odd prime powers. For mixed m require d=1 and, if r/q divides either q−1 or q+1, also d=q. These choices suffice by the [local prime argument](support.md#4-certifying-all-exponents-at-once). Different multipliers may have different witnesses. With at least five primes r/q≥210>q+1.

**Why this became practical.** For a given ℓ, tabulate χ(P(x)) through one full period of consecutive Pell pairs. When adjoining a new prime p to the radical, update the whole table by

    T_new(x) = T_old(x) T_old(px).

The two factors account for the divisors without and with p. After all updates, one lookup at v replaces up to 65,536 individual character evaluations. Reuse the table over all allowed exponents on that set of primes.

| Primes in m | Orders checked | Additional multipliers |
|---:|---:|---:|
| 1 | 47 | 0 |
| 2 | 1,035 | 751 |
| 3 | 12,762 | 3,722 |
| 4 | 104,026 | 1,620 |
| 5 | 598,506 | 0 |
| 6 | 2,526,422 | 0 |
| 7 | 8,008,262 | 0 |
| 8 | 19,312,101 | 0 |
| 9 | 35,617,397 | 0 |
| 10 | 50,151,887 | 0 |
| 11 | 53,423,103 | 0 |
| 12 | 42,260,112 | 0 |
| 13 | 24,029,568 | 0 |
| 14 | 9,274,176 | 0 |
| 15 | 2,173,392 | 0 |
| 16 | 233,280 | 0 |
| **Total** | **247,726,076** | **6,093** |

For a check on completeness, if p occurs to exponent aₚ in B the coefficient of Xʲ in ∏(1+aₚX) counts divisors with j distinct primes. Remove 1,2,7,30 before comparing. Each support and each exponent tuple is visited once per implementation.

### 4. Recover all identities and count the roots

By [square-class separation](support.md#1-separating-the-factors) and [the exceptional-order proof](orders.md#2-the-exceptional-orders), a relation can use only orders 3,4,6,7,30. Substituting the known identities and checking 39,374 nonzero residual exponent vectors with rational intervals leaves only the [two blocks of solutions](four-primes.md#why-this-gives-the-primitive-identities). Thus the primitive identities, up to reversal and when available, are

    c(1/7)  = c(2/7)c(3/7)
    c(1/30) = c(11/30)c(1/3)
    c(7/30) = c(13/30)c(1/3)
    c(1/30)c(13/30) = c(7/30)c(11/30).

In particular the proposed classification forces the denominators of any relation to divide **210**. The algebraic search alone stops at 53. The arithmetic step removes all remaining primes above seven from actual relations.

At sevenths the three bits give seven absolute outputs. The two equal outputs have opposite signs, so they save a term only when the independent overall sign is available, i.e. n is even. This explains 14. At thirtieths, including the shared third, five bits give 24 absolute outputs and the sign choice is always available. The blocks are independent. The [counting argument and multiplicity table](orders.md#4-count-the-images) therefore apply for every width, giving the opening table. In particular the set of simple widths has density 189/210 = 9/10. This reasoning does not establish general irreducibility.

## Reproduce the computation

Run these commands from the repository root with Node.js 18 or newer. The checks are deterministic and require no third-party packages. The large sweeps may take several minutes.

```sh
node dominoes/directions.js
node dominoes/ambiguity.js
node dominoes/separate.js
node dominoes/verify53.js
node dominoes/replay53.js
node dominoes/orders.js
```

The first three implement the [97](lift97.md) and [53](lift53.md) reductions. The last command checks the residual exponent vectors and bit maps, and also runs a historical million-order sweep that is unnecessary for this proof.

* [verify53.js](verify53.js) uses the Pell recurrence and marks the nonzero squares modulo each test prime. For one through five factors it tries odd primes up to 317. For larger supports it selects primes up to 1,021 whose first positive zero index has a prime factor above 53. This filter affects speed only. Every accepted witness is checked directly. The largest successful prime used was 733.
* [replay53.js](replay53.js) uses matrix powers and Euler’s criterion. It checks the chosen period by powering the matrix. It caches tables for subsets of the first 14 primes and treats 47 and 53 explicitly, using a different list of test primes. It enumerates the divisors of the radical directly for supports of size at most four and for 3,778 cases missed by the fast tests. Its largest test prime used was 1,447.

Neither program constructs m in floating point. They split v into two integer products, check that both are safe integers and reduce each before multiplying residues. All table indices and modular products fit exactly in JavaScript integers below 2^53. For example the period modulo ℓ is at most ℓ² by invertibility of the pair update, and even its square is below 2^53 here. The two implementations agree on the counts above. They share the mathematical criterion. Agreement does not independently validate that criterion or the reduction to B.

## A separate six-prime result

Even without the new 53 reduction, the [previous argument](four-primes.md) extends to **at most six distinct primes ≤97 in n**, with unrestricted exponents and unrestricted larger primes. Under the earlier B₉₇, the coefficient of X⁶ in the divisor-count polynomial gives 74,280,246 additional tests. The second multiplier is never needed. All passed both [the four-plus-two split](six-primes.js) and [the three-plus-three split](replay-six.js).

```sh
node dominoes/six-primes.js
node dominoes/replay-six.js
```

These checks use the same character product with six primes. Together with the earlier checks up to five primes, this gives a fallback even if the smaller modulus needs revision. The first caches the four largest prime updates and the second the three smallest. Both check the safe range for v, and both test any remaining cases by expanding the 64 factors directly. These commands are optional for the all-width argument.
