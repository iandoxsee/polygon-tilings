# Two rings force at most three lengths on a heptagon

**Proposed computer-assisted theorem.** Suppose a strictly convex heptagon has two complete edge-to-edge coronas of congruent copies. Then it has **at most three distinct side lengths**. Reflections are allowed. We require that the center and every tile touching it, even at just a vertex, have a full neighborhood covered, with whole edges matched along the rays at their vertices.

![Elimination counts and the final projection obstruction](second.svg)

[Mann's conjecture, discussed by Džuklevski](https://arxiv.org/abs/2612.06357v1), predicts that a convex polygon with seven or more sides cannot support two rings. It is the distance to failure that matters. Even though such a polygon cannot tile the plane, the first ring can exist. The second ring requires each tile in the first to have a ring of its own. Neighbors must agree on what the other side of a shared edge looks like.

This result leaves one, two or three lengths and the separate question of partial contacts open here. It does not use the proposed 60° bound.

## From 615 records to six

Use [the first-ring enumeration](heptagon.md). Five or more lengths have already been excluded. For exactly four lengths, keep **all** 615 records before the additional gap exclusion. Each records the opposing edge choices E and a set R of angle inequalities. Number the sides and vertices from zero, so side i runs from i to i+1 modulo seven. Give each copy its own transported numbering, including reflected copies.

1. **Reciprocity.** Suppose side i sees the endpoints a,b of its neighbor, in that order. When the neighbor becomes the center, its side a must see i,i+1 if b = a+1. In the opposite case its side b must see i+1,i. Require some record with this reverse choice for each of the seven sides. This leaves 281 records.
2. **Common angles.** The neighbor and center have the same indexed angles. Disallow a pair if the union of their two row sets contains any of the [certified contradictions](four-weights.txt). Require a possible reverse choice on every side again. This leaves 32 records, all with word **AABACCD**.
3. **Closing the star at vertex 5.** The two edges incident there both have length C. Check whether the two forced neighbors can be linked by any sequence of corners whose tiles themselves admit first rings. This leaves six records.

Each step is necessary. We allow different witnesses for different sides, and a missing certificate never excludes a pair.

### The directed walk in step 3

At a vertex j of a tile, traverse its corner from the ray to j−1 to the ray to j+1. Denote it by (j,+). The reverse traversal is (j,−). If E[j−1] = (a,b) and E[j] = (c,d), the three successive corners encountered are

    (b, sign of the step from b to a), (j,+), (c, sign of the step from d to c).

The step is positive for +1 modulo seven and negative for −1. The preceding corner **ends** with the ray from b to a. The next corner **starts** with the ray from c to d. This explains the opposite order in the two sign formulas. Also include the reversed triple with all signs negated.

Build these triples from every first-ring record compatible with the center's rows by the common-angle test. A triple (u,v,w) gives the directed move (u,v) → (v,w). If the center's vertex 5 gives (a,b,c), require a path from (b,c) to (a,b). Every corner other than the central one belongs to a tile touching the center, so each move in an actual star must be available. The graph deliberately allows paths with the wrong angle sum.

## Why the last six cannot close

Measure angles in units of π and write dᵢ for the exterior turn at vertex i. Thus 0 < dᵢ < 1 and their sum is 2. Put c = 1 − d₄, the interior angle at vertex 4. Every remaining record contains rows 133, 2244, 555 and either 046 or both 0044 and 4466. Each row of interior angles sums to at most 2, giving

    d₁ + 2d₃ ≥ 1,    d₂ ≥ c,    d₅ ≥ 1/3,    d₀ + d₆ ≥ c.

In the alternative with both doubled rows we even have d₀ ≥ c and d₆ ≥ c. Using the sum of turns,

    d₃ ≥ 1 − d₁ − d₃ = d₀ + d₂ + d₅ + d₆ − c ≥ c + d₅.
    d₃ ≤ 1 − c − d₅ ≤ 2/3.
    d₀ + d₁ + d₂ = 1 + c − d₃ − d₅ − d₆ ≤ 1/3.

Orient the boundary counterclockwise. Project its seven directed edge vectors onto the direction of side 2.

* Side 2 contributes its full positive length B. Side 6 is within a turn of 1/3 of side 2 through the wraparound, so its contribution is positive.
* The three A sides are 0, 1, 3. Each of the first two contributes at least A/2 since it is within 1/3 of side 2. Side 3 contributes at least −A/2 since its turn from side 2 is at most 2/3.
* The C sides 4 and 5 are equally long. Their sum points along their angular bisector because their separation is d₅ < 1. Its direction measured from side 2 is

      d₃ + d₄ + d₅/2 ≥ 1 + 3d₅/2 ≥ 3/2.

  It is below 2 by the total turn. Thus the pair contributes a nonnegative projection.

The total projection is strictly positive, contradicting closure of the heptagon.

## Reproduce the finite part

From this folder run `python3 second.py --four` with assertions enabled. The [verifier](second.py) imports the existing first-ring search, verifies its integer weights, checks the four stage counts and checks that every final record includes the rows used above. The proof that the directed walk is necessary and the projection argument are mathematical steps for review.
