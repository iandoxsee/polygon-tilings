# How much does the recurrence order drop?

**Later work.** The [all-width draft](all-widths.md) proposes a proof of the complete subset classification and minimum order. This page records an earlier step.

**Extension.** The [five-prime argument](four-primes.md) covers every n with at most five distinct primes ≤ 97 and no restriction on larger primes. The proposed factors follow from Guo and Tao’s primitive-identity conjecture. See [prior work](priority.md).

**Proposed computer-assisted result.** For a positive width k, put n = k+1 and M = 2^ceil(k/2). Suppose **k ≤ 999,999 or every prime divisor of n is at most 19**. The shortest homogeneous constant-coefficient recurrence for the domino counts as the length varies has order

    M × (7/8)^[14 divides n] × (3/4)^[30 divides n].

A bracket is one if true and zero otherwise. Both discounts apply once when 210 divides n. The formula also holds without a size bound under the norm hypothesis below.

| Width | Entries in the product expansion | Distinct bases = recurrence order |
|---:|---:|---:|
| 6 | 8 | 8 |
| 13 | 128 | 112 |
| 29 | 32,768 | 24,576 |
| 209 | 2^105 | 21 × 2^100 |

![Four sample divisibility tests](widths.svg)

[The rectangle product](stanley.md) explains why distinct bases count the order. In particular the proposed formula implies the criterion in [Guo and Tao, Conjecture 10](https://arxiv.org/abs/2605.28195v1) in the stated range. Their Theorem 4 supplies the sources of collisions. We ask how many different bases remain after *all* identifications. The proof uses the [prime support argument](support.md), including its prime-power inputs. The finite check below does not verify those theoretical arguments. Independent review is needed.

## 1. A sufficient hypothesis on n

For each m dividing n with φ(m)/2 ≥ 3, **except 7 and 30**, require the norm Lₘ of 6+2cos(2π/m) in the real cyclotomic field of order m to have an odd prime factor outside m occurring to odd exponent. Call such an order good.

Put c(t) = cos(πt) + √(1+cos²(πt)) for 0 < t < 1/2. The available t are j/n in this interval. Each occurs once and has reduced denominator m dividing n. Use a bit to record the choice between c(t) and −1/c(t), with 1 selecting c(t). Two products have equal absolute value just when

    ∏ c(t)^e(t) = 1,

where e is the difference of bit vectors. Indeed their absolute ratio is the square of the displayed product. For odd k we can select either overall sign. For even k the two products must also have the same parity of the number of zero bits to be equal.

By [Sections 1–2 of the support argument](support.md#1-separating-the-factors), each square class of d(t) = 6+2cos(2πt) in ℚ(ζ₂ₙ) satisfies a separate relation. For good orders these classes have orbits of size φ(m)/2 and are distinct within and across good orders. We must still separate them from the exceptions, including when 14 and 30 divide n.

## 2. The exceptional orders

We use the identities underlying the two collision families of Guo and Tao.

    c(1/7)  = c(2/7) c(3/7)
    c(1/30) = c(11/30) c(1/3)
    c(7/30) = c(13/30) c(1/3)

For clarity the last two can be checked together. Put (a,b) equal to (1,11) or (7,13) times π/30 and set x = cos a, y = cos b. The pair cos(a+b), cos(a−b) is respectively ((√5−1)/4,1/2) or (−1/2,(√5+1)/4). Using the sum and product gives

    4(x²+y²) − 4√5 xy = 1.

Thus 2x−√5 y = √(1+y²), with positive sign since in both cases x > 1/√2 and y < 1/2. This says arsinh x = arsinh y + arsinh(1/2), as required.

In each three-term identity all three square classes must coincide. Otherwise some class gives a singleton relation, impossible since c(t)>1. Hence all seventh classes form a single fixed class, and all thirtieth classes equal the fixed class of 1/3. These and the rational d values at orders 3, 4 and 6 cannot meet a good class by orbit size.

The other small orders 5, 8, 10, 12 have orbits of size at most two, again too small to meet a good class. Their norms are 29, 34, 41, 33. As in [Section 3 there](support.md#3-small-orders-and-seven), use respectively the primes 29, 17, 41, 11. Each occurs once in its norm, divides none of the other exceptional norms (including 5, 6, 7, 169, 961 for orders 3, 4, 6, 7, 30), and divides no exceptional order. In the compositum of two exceptional real fields under comparison the valuation stays odd at a prime belonging to the chosen value. It is zero at a conjugate prime belonging to the other value of the same small order. A value of a different exceptional order has valuation zero at both. The abelian field observation of Section 1 there therefore separates the classes across these orders.

Consequently good indices occur alone, and each of 5, 8, 10, 12 contributes classes of size at most two. These indices have e = 0 since the c values are distinct and greater than one. Only orders 3, 4, 6, 7, 30 remain.

## 3. No further identifications

Substitute the three displayed identities in the remaining relation, using zero bits for absent orders in both choices. The remaining powers have the following absolute bounds.

| Argument | 1/4 | 1/6 | 1/3 | 2/7 | 3/7 | 11/30 | 13/30 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Bound | 1 | 1 | 3 | 2 | 2 | 2 | 2 |

[The checker](orders.js) excludes all 39,374 nonzero vectors in this box. For each m used, the monic polynomial Uₘ₋₁(T/2) has the m−1 roots 2cos(jπ/m) in decreasing order. The checker certifies that many disjoint intervals with opposite endpoint signs using the integer recurrence for U. For each required root A it brackets the positive root of T²−AT−1, which is c(j/m). It multiplies intervals for the positive and negative powers on opposite sides of the equality and checks they are disjoint. All endpoint calculations use integers. Floating point only suggests intervals.

Thus two absolute products coincide exactly when their bit sums agree after substitution.

## 4. Count the images

* Sevenths contribute three bits a,b,c, in order of numerator. Substitution gives (a+b,a+c), with seven different outputs. Only 100 and 011 agree. They have opposite sign in the original expansion. If n is odd, thirtieths are absent and no other bits can differ, so all eight entries remain distinct. If n is even, the independent overall sign makes both signs available for each absolute value, giving the factor 7/8 when 14 divides n.
* Thirtieths, when present, come with thirds and the overall sign. In order of numerators 1,7,11,13,10 over 30 the five bits a,b,c,d,e give (a+c,b+d,a+b+e). These have 24 different images, by enumerating the 32 inputs as in the checker. This gives 24/32 = 3/4.

The two maps use disjoint bits and separate output coordinates, so their factors multiply. The overall sign, when available, is counted only once.

## How many times does each root occur?

Keep the hypothesis of Section 1. At sevenths the map from eight inputs has six singleton fibers and one pair. At thirtieths the map from 32 inputs has 18 singleton fibers, four pairs and two triples. A fiber here means all inputs giving one output. For example, to obtain (1,1,1) from the second map, choose (a,b) from (0,0), (0,1), (1,0). The other three bits are then forced. This gives a triple.

The following counts are for Stanley's explicit polynomial, before reduction. Multiply every entry in the row by M divided by the block size. The overall sign counts as part of the remaining choices. For odd n the opposite signs at sevenths keep the entries separate as above.

| Divisors of n present | Block size | Simple | Double | Triple | Fourfold | Sixfold |
|---|---:|---:|---:|---:|---:|---:|
| Neither | 1 | 1 | 0 | 0 | 0 | 0 |
| 14 only | 8 | 6 | 1 | 0 | 0 | 0 |
| 30 only | 32 | 18 | 4 | 2 | 0 | 0 |
| Both | 256 | 108 | 42 | 12 | 4 | 2 |

For the last row multiply fiber sizes from independent blocks. For instance a double root comes from a pair and a singleton in either order, giving 1×18 + 6×4 = 42. The largest multiplicity in the stated range is six, first attained at width 209.

**Without the norm hypothesis**, the displayed orders in the opening formula still give upper bounds for all widths. The identities produce the indicated groups of equal products regardless of further relations. Any extra coincidences would merge groups. In particular every width one less than a multiple of 210 has a root of multiplicity at least six in the explicit polynomial.

### An independent check at three widths

Run `node dominoes/examples.js`. The [short program](examples.js) computes the products directly over finite fields.

| Width | Simple | Double | Triple | Distinct |
|---:|---:|---:|---:|---:|
| 6 | 8 | 0 | 0 | 8 |
| 13 | 96 | 16 | 0 | 112 |
| 29 | 18,432 | 4,096 | 2,048 | 24,576 |

For each example the program verifies a prime p, a primitive 2n-th root z modulo p and a nonsquare f. It checks the two roots of each quadratic with sum zʲ+z⁻ʲ and product −1 in the field obtained by adjoining √f. The choice of which root comes first is immaterial because we take every product, including the extra signs when n is even.

Why does this give a rigorous lower bound on the number of distinct bases in characteristic zero? All bases are algebraic integers. Map the primitive root in the cyclotomic ring to z (its exact order and p not dividing 2n ensure the cyclotomic equation). Extend this reduction to the algebraic integers generated by the quadratic roots using a prime above the kernel, with values in an algebraic closure of the finite field. The reduced pairs must be exactly the pairs the program checks, as multisets. Reduction can merge distinct bases but cannot separate equal ones. The counts reach the unconditional upper bounds above, so there are no additional mergers in either step. These three examples thus work independently of the Pell estimates and the square-class argument.

## 5. Check the norm hypothesis

Run `node dominoes/orders.js` from the repository root. Expected output follows.

```text
Nonzero exponent vectors excluded 39374
1000000 921264 173
```

Prime powers use the [earlier estimates](README.md). For every mixed m ≤ 1,000,000 except 30, the program uses the [Pell character test](support.md#4-certifying-all-exponents-at-once) directly at m. With r the product of the distinct primes of m, v = m/r and p the largest prime of r, Lₘ is odd. The only possible common prime with m is p, and only if r/p divides p−1 or p+1. The checker certifies that Lₘ and, when needed, p Lₘ are nonsquares. It finds a negative quadratic character by multiplying the characters of Pell numbers P(vd) over d dividing r, including the multiplier when needed. A zero term disqualifies that test prime. This is valid by the Möbius formula because inversion preserves nonzero signs. The program computes each period by returning to the initial Pell pair. These modular calculations use exact integers well below 2^53.

The last line reports the cutoff, the number of mixed orders checked and the largest witness prime used. The cutoff applies to n, one more than the width. No claim of priority or proof for all n is made.

## 6. An infinite family with both sources of repetitions

There is no width cutoff when all primes dividing n are at most 19. For instance, take n = 210^a for **any positive integer a**. The order is 21M/32, and the explicit denominator has M/128 different roots of multiplicity six. This counts the full recurrence in length, including the zeros at odd lengths.

Use [the earlier verification](support.md#4-certifying-all-exponents-at-once) for every mixed radical r without a factor of 14 or 30, and the same prime-power estimates as before. The remaining radicals are products of subsets of the eight primes through 19 containing {2,7} or {2,3,5}. There are 64+32−16 = 80 such subsets.

Run `node dominoes/repeat-support.js` with Node.js 18 or newer for these 80 cases, in addition to the earlier checks. The [program](repeat-support.js) uses the same modular test as in Section 5 with one modification. For a common multiple B of the Pell periods used, start at residue 1 and close under multiplication by each prime of r modulo B. This visits every possible v = m/r modulo B. A table is used only if the Pell pair returns to (0,1) in a period dividing B. A radical passes if every needed sign is witnessed at every required residue. The program retries failures with other periods.

There is one exception to the residue check. For r = 30 and 30 dividing B, skip the sign test at residue 1, but still visit its successors. Every v > 1 made from 2, 3 and 5 has a prime factor in common with B and therefore cannot be 1 modulo B. The only case set aside is exactly m = 30, already handled by the identities. When 30 does not divide B the program makes no exception. All divisors times residues are bounded by 9,699,690 × 416,640, within exact integer range.

| B | Radicals still unresolved |
|---:|---:|
| 27,720 | 31 |
| 110,880 | 30 |
| 44,928 | 20 |
| 56,000 | 16 |
| 84,672 | 9 |
| 137,280 | 7 |
| 114,240 | 7 |
| 127,680 | 4 |
| 154,560 | 3 |
| 389,760 | 1 |
| 416,640 | 0 |

Thus every mixed divisor other than 30 passes the test for the norm hypothesis, completing this unbounded case.
