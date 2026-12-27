# Two rings with three repeated lengths force an angle below 15°

**Later result.** The [projection argument](balanced.md) now excludes both words even with arbitrarily sharp corners. This earlier step is retained for its method.

**Proposed computer-assisted result.** Let a strictly convex heptagon have exactly three distinct side lengths, each used at least twice. If it admits two complete edge-to-edge rings of congruent copies, **its smallest interior angle is strictly below 15°**. Reflections are allowed. We use [the same contact assumptions](second.md) as before. This does not exclude very sharp corners, partial contacts or patterns with a length used just once.

![The two open patterns are the last two in the main group](three.svg)

The [previous exclusions](three.md) leave only AABACCB and AABBACC. Suppose all angles are at least 15°. Then even a vertex packed with the sharpest corners can contain at most 24 tiles. We can impose an exact angle sum at every vertex of the center, with a single common choice of angles for all seven.

## Finite reduction

Number sides and vertices starting at zero, side i running from i to i+1. Write tᵢ for the interior angle in units of π, and dᵢ = 1−tᵢ for the exterior turn. We have

    Σ dᵢ = 2,    0 < dᵢ ≤ 11/12.

Use the [first-ring relaxation and reciprocal matching](three.md#what-is-checked). As there, the first ring may delete loops in the graph of side lengths, yielding angle sums at most 2. For each central record, build a directed graph from all allowable first-ring records of its neighbors. An oriented corner records its transported index and traversal direction. The graph moves from (a,b) to (b,c) whenever the three oriented corners occur consecutively, including reverse readings with signs flipped. See [the orientation formulas](second.md#the-directed-walk-in-step-3).

For each central triple (a,b,c), start with those three angles and state (b,c). Extend by all allowed moves up to 24 corners. A path can close when the next two moves can append a and b, repeating the initial corners. Only in this case record the **equality** that the accumulated angles sum to 2. Continue exploring longer paths too. We now keep loops, since deleting them could change an equality. A repeated search state can be skipped only when both the ordered pair and the full vector of angle multiplicities agree. Every partial sum is at most 2, and four distinct indices already give a sum greater than 2 by strict convexity and the angle sum 5.

Take one such equality per vertex in every possible combination, adjoining them to the central inequalities. Reject by the certificate below. Different stars can still use inconsistent neighbor choices. This relaxation can add spurious survivors but preserves every genuine ring.

| Word | First-ring records | Reciprocal with common inequalities | Joint choices of seven completed stars |
|---|---:|---:|---:|
| AABACCB | 347 | 180 | 3 |
| AABBACC | 296 | 208 | 36 |

A string such as 0233 below means t₀+t₂+2t₃ = 2. The checker verifies that every final system contains the equalities used in one of the next arguments. Counts include different search records leading to the same equations.

### Certificate for every angle rejection

An inequality becomes c·d ≥ b with c the count vector and b its entry sum minus two. Include its negative for equality. The [verifier](acute.js) uses a linear programming tableau only to suggest nonnegative integer weights. It checks the weighted sum against the original rows. Sort its coefficients C₁ ≥ ⋯ ≥ C₇ and write B for its right side. The largest possible value of 12 C·d in the closed box is

    11 C₁ + 11 C₂ + 2 C₃.

This fills the largest coefficients first. When C₃ > C₇ the maximum cannot be reached with all turns positive. Reject if 12B exceeds the bound, or equals it in that strict case. The checker uses at most seven nonzero weights, each at most ten million, and row entries of absolute value at most 24. All certificate arithmetic is exact within the JavaScript integer range. The tableau's success in finding weights is unnecessary for soundness.

## Why the surviving directions cannot close

Orient the boundary counterclockwise. All angles and directions below are in units of π. The sum of two equal-length vectors separated by less than one half-turn points along their internal bisector. In each case we find a positive total projection, contradicting the zero vector required around a polygon.

### AABACCB

One system has 046, 133, 2244, 555. This is precisely the [four-length projection argument](second.md#why-the-last-six-cannot-close) with the former side D now of length B. The argument used only positivity of D.

The other two systems have 0233, 144, 2233, 3333346, 555. Put t = t₃. Solving together with the angle sum gives

    t₀ = t₂ = 1−t,   t₄ = 5/6−3t,   t₅ = 2/3,
    t₁ = 1/3+6t,     t₆ = 7/6−2t.

In particular 1/12 < t < 1/9 by t₆,t₁ < 1. Measure directions from side 2.

* A sides 1 and 3 point at −t and 1−t, so cancel. Side 0 points at −(2/3−5t).
* B sides 2 and 6 point at zero and −(2/3−4t).
* C sides 4 and 5 have bisector 4/3+2t, strictly between 3/2 and 2.

All remaining contributions project positively on side 2.

### AABBACC

Reflect if necessary by sending vertex i to 2−i modulo seven, exchanging B and C. Every final system now contains 155, 234, 666 and either 0044 or a row consisting of 0, r copies of 4, and 5 for r ≥ 2.

Set c = t₄ and x = t₅. Then t₁ = 2−2x, d₂+d₃ = c, and d₆ = 1/3. In particular x > 1/2. With 0044 the angle sum gives c+x = 2/3. Otherwise it gives rc+2x = 5/3 and t₀ = 1/3+x. In both cases x < 2/3 and c < 1/3.

Measure directions from side 1.

* A sides 1 and 4 cancel because d₂+d₃+d₄ = 1. The remaining A side 0 points at −d₁ = 1−2x, strictly between −1/3 and zero.
* B sides 2 and 3 point at d₂ and c, both strictly between zero and 1/3.
* C sides 5 and 6 have bisector 1 + d₅ + d₆/2, equivalent to 1/6−x modulo two. This is strictly between −1/2 and −1/3.

Thus the total projection on side 1 is positive.

## Replay

Run `node explorations/acute.js` from the repository root. No packages are needed. The output gives the three counts in each row above and the number assigned to the first geometric case for that word. The earlier ten exclusions have a [separate replay](three.md#reproduce). The geometric reductions and projection arguments require independent review.
