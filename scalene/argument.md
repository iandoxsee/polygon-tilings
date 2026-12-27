# Congruent scalene triangles in an equilateral triangle

**Proposed computer-assisted theorem.** For 1 ≤ N ≤ 134 an equilateral triangle admits a tiling by N congruent scalene triangles exactly when N = 2m² or N = 6m² for a positive integer m. All such tilings in this range use a 30°–60°–90° tile. Reflections and vertices in the middle of other edges are allowed.

The complete list of counts is **2, 6, 8, 18, 24, 32, 50, 54, 72, 96, 98 and 128**. For example, 96 works by dividing the board into 16 congruent equilateral triangles and cutting each along all three medians. At 24 and 96 the exclusions below concern specific non-right tiles. The first non-right candidate beyond the theorem is 3–5–7 at side 45, with 135 pieces. [Bonfioli, Theorem 6.3](https://github.com/ElVec1o/erdos634_primes_and_N200) reports an exclusion at 135 and credits D. Paliy for an earlier announcement. If we import this result, the same classification extends **through 159** with the same two families. There are no further non-right candidates until 160, and the next right counts after 128 are 150 and 162. Thus the extended list also includes **150 = 6·5²**. The 135 exclusion is external to the replay. At 160 the candidate is (5,8,7) on side 80. A trial capped at 30 million nodes was inconclusive.

## 1. From counts to tiles

Use the classification attributed to M. Laczkovich in Section 1 of Michael Beeson, [*Tiling an Equilateral Triangle*, v4](https://arxiv.org/abs/1812.07014v4), and the divisibility theorem credited to J. P. Harries there (Theorem 7 and Corollary 1). These are external inputs to the reduction. The search for an individual specified tile does not require the classification.

For a right scalene candidate, normalize the sides to 1, √3, 2. The outer side X satisfies X² = 2N and is a nonnegative integer combination of 1 and √3. The irrational cross term in the square must vanish, so 2N is a square or three times a square. In either case the integer being squared must be even. This gives the two families. Conversely, subdivide the board into m² congruent equilateral triangles, then cut each by one altitude or by all three medians.

Otherwise a scalene tile has a 60° or 120° angle γ and primitive integer sides a,b,c after scaling, with a < b and c opposite γ. For some integer m ≥ 1,

    N = m²ab,     X = mab,     c² = a² + b² ∓ ab.

Enumerating square divisors m² of N and coprime factor pairs ab gives the following complete non-right list. Coprimality follows since any prime dividing both a and b divides c. The proof files total 5,396,508 nodes.

| N | a | b | c | γ | m | X | Proof nodes |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 15 | 3 | 5 | 7 | 120° | 1 | 15 | 77 |
| 24 | 3 | 8 | 7 | 60° | 1 | 24 | 19 |
| 40 | 5 | 8 | 7 | 60° | 1 | 40 | 173 |
| 56 | 7 | 8 | 13 | 120° | 1 | 56 | 120,153 |
| 60 | 3 | 5 | 7 | 120° | 2 | 30 | 1,518,568 |
| 80 | 5 | 16 | 19 | 120° | 1 | 80 | 523,320 |
| 96 | 3 | 8 | 7 | 60° | 2 | 48 | 2,100,834 |
| 105 | 5 | 21 | 19 | 60° | 1 | 105 | 21,384 |
| 105 | 7 | 15 | 13 | 60° | 1 | 105 | 47,473 |
| 120 | 8 | 15 | 13 | 60° | 1 | 120 | 1,064,507 |

See `candidates.py` and [the reproduction instructions](README.md). Beeson already excludes the non-right cases at 15 and 24 in the discussion around Tables 1–2. We include them for a uniform test. [Prior work](../LITERATURE.md) also covers 56, 60, 105 and 120. These files give separate certificates. The 40-piece case has a [short geometric proof](../forty/README.md) as well.

## 2. The local proof rules

Write α and β for the angles opposite a and b. In the 60° rows, 2 cos α = (2b−a)/c is rational and strictly between 1 and 2. It cannot be a rational algebraic integer. Thus α/π is irrational, and β = 120°−α. In a sum of tile angles equal to a rational multiple of π the counts of α and β must be equal. In particular each board corner has one γ. In the 120° rows we use no such corner restriction. The two acute angles instead add to 60°.

**Corner rule.** Suppose part of a tiling is already present and at a point P an empty sector of angle θ strictly between 0 and 180° is bounded by two occupied edges or the board. Let u be its starting ray and v its ending ray in counterclockwise order. Any completion has a tile at P with a side along u. The tile must have a vertex there because a point in the relative interior of a tile edge takes up a straight angle. There are at most six options, one per ordering (d,e,f) of the three lengths. Its vertices are P, P+du, P+ew, where u and w have unit length and w is u rotated counterclockwise by the angle opposite f. The angle left over up to v must be a nonnegative combination of tile angles. This is a finite exact test because θ < 180° and the tile angles are positive.

**Blocked-segment rule.** Suppose Pu is backed for distance L by existing edges or the board, with the side to fill on the left. Suppose at distance L the board ends or some already placed tile enters the open left half-plane at that endpoint, preventing an edge from running through it. In a completion, each tile supporting the segment on the left has a full edge contained on it. Extension through P is impossible by the corner rule. Extension through the far endpoint would require the left half-plane locally, which is obstructed. Consequently

    L ∈ {ia + jb + kc : i,j,k ≥ 0 integers}.

If the prospective first edge has length d, then L−d must belong to the same set. Use the reflected test on the v side when w = v. The proof permits arbitrary intermediate subdivisions. There is no assumption that a single tile must fill the opposite side.

**Why this is stronger than a boundary test.** Every new tile can create further convex gaps with blocked sides. The proof may choose any such gap for its next branch. The choice is a search heuristic. The checker verifies each chosen gap locally and considers every legal first tile.

## 3. How the certificates establish impossibility

The search starts at the origin of the board. For γ = 60°, reflection permits the length b along the horizontal base because the only corner tile angle is γ. For γ = 120°, all first placements are tested. At every node the solver records a point P, rays u and v, and two optional claimed blocked lengths. The checker reads these records in preorder. It reconstructs the placed triangles along the current branch, without using the generator's list of gaps, direction-selection heuristic or connected components.

1. The checker verifies that P is in the board, u and v are unit vectors, and the angle from u to v is strictly between 0 and 180°. It checks support at both rays, the board's tangent constraints, and emptiness. For an incident triangle it tests the interior bisector u+v and rejects any incident edge ray strictly inside the sector. If no edge ray is strictly inside, occupancy is constant throughout its open angle.
2. Each positive claimed length is checked by summing collinear support intervals clipped to the segment. Same-side supports have disjoint relative interiors by nonoverlap. A far-end obstruction is required. Zero means the rule is unused.
3. The checker enumerates all possible first triangles itself. It checks the sector and residual angle, the applicable length sums, containment and interior disjointness. Interior separation of convex triangles is tested with the normals of their six edges. It requests a child record for every surviving placement. A leaf is accepted only when no choice remains.
4. A missing record, surplus record, arithmetic failure, invalid claim, or branch reaching N tiles aborts verification. If a completion existed, at least one child of the root would allow a completion. Continuing down the finite tree would contradict the leaf test.

The generator uses triangular coordinates. The checker instead uses coordinates (x,y) with physical position (x,√3 y)/(2S), S = c⁸. A unit ray satisfies x²+3y² = 4S². For a proposed triangle the rotation through the angle opposite f acts on (x,y) by the matrix

    1/(2de) · [ d²+e²−f²    −3ab ]
              [ ab           d²+e²−f² ].

This follows from the cosine and area formulas since sin γ = √3/2 in both cases. With σ = −1 for γ = 60° and +1 for γ = 120°, the cosine numerators over 2c for α, β and γ are 2b+σa, 2a+σb and −σc. The corresponding sine numerators over 2c are √3 times a, b and c. The checker independently enumerates possible angle sums below π by successive addition in nondecreasing angle-index order. It tests cosines, injective on that range. All division remainders must be zero. The fixed scale is an exact representation checked during the run. If more precision were needed the program would abort rather than skip a position. There is no discretization hypothesis on an unknown tiling. The supplied runs use signed 64-bit coordinates, signed 128-bit products and compiler checks for undefined arithmetic.

The files `segment_search.cpp` and `replay.cpp` are separate implementations written during this investigation. Both use the same underlying corner and segment lemmas. A program replay is not a formalization in a proof assistant. For 96 and the two 105 candidates a separate search configuration also exhausted the branches with the blocked-length tests disabled. That run shares code with the generator and is a sensitivity test. It visited 13,402,948 nodes for 96 and 25,439,261 and 22,114,149 nodes for the two 105 rows respectively. Some search choices also changed, so these figures are indicative.

## 4. An obstruction for infinitely many tile shapes

There is also a short arithmetic test for any primitive integer triangle with a < b and γ = 60°. Suppose a blocked segment of r consecutive c-edges has on the opposite side some shorter or longer edges. Cancel the c-edges common in count to both sides. Then

    jc = ℓa + kb,      1 ≤ j ≤ r,     0 ≤ k < j.

Here c < b. Since c² ≡ b² modulo a and a,b are coprime, **a divides j²−k²**. In particular every run of fewer than √a consecutive c-edges blocked at both ends must match exclusively with c-edges. For both 105 candidates, this forces two blocked c-edges to match two c-edges on the other side.

For a sharp example, fix any positive integer t and take

    a = 2t+1,     b = 3t²+4t+1,     c = 3t²+3t+1.

These are primitive 60° triangles. Indeed c = b−t and b = a²−t², giving the cosine identity, and 4b ≡ −1, 4c ≡ 1 modulo a. Now the length equation implies j+k ≡ 0 modulo 2t+1. Since k < j, one must have j ≥ t+1. Hence every blocked run of at most t consecutive c-edges matches edge for edge. At the very next length the arithmetic obstruction disappears, since

    (t+1)c = (t+1)a + t b.

This last identity is only an arithmetic possibility. The 3–7–8 and 5–19–21 candidates are t = 1 and t = 2 respectively. In particular, two consecutive 7-edges can be matched in length by 3+3+8. That is why the short 40-piece proof does not transfer verbatim to 96.

## 5. A global consequence at the smallest candidate scale

**Proposed theorem.** For the family in Section 4, any tiling at X = ab, N = ab must have at least three straight segments with disjoint relative interiors, each containing at least 3t split contacts. In particular at least 9t distinct tile vertices must lie strictly inside edges of other tiles.

Here are the details. The propagation argument uses the directed-segment idea of Laczkovich, discussed in Sections 5 and 7 of Beeson. A split contact is a point where one side of the interface is unbroken and the other side has a tile vertex.

**Starting a path.** Each board side must contain both an a-edge and a b-edge. With i,j,k edges of lengths a,b,c, the i+k occurrences of β from those boundary tiles need separate interior junctions of that board side. There are only i+j+k−1 of them, giving j ≥ 1. Counting α gives i ≥ 1. At length ab the equation ia+jb = ab has no positive solution, by coprimality. Hence each side contains a c-edge as well. It starts and ends with a- or b-edges, since the board corners are γ. There are at least two transitions between c and non-c per board side.

**Following the transition.** At such a transition, the half-plane is tiled by α,β,γ. Exactly two incident tile-edge occurrences have length c, one from each of α and β. One is on the boundary line, so exactly one of the two interior rays starts with c on one side and a non-c edge on the other. Follow this ray along the consecutive c-edges on the first side.

Stop at the first common break, meaning a vertex of supporting edges on both sides, or where the c-run ends, whichever comes first. If the two events coincide, treat it as a common break. The run cannot go on forever. If it ends without a common break, the opposite tile is unbroken there. The continuing half-plane has a c to non-c transition along its straight boundary. Thus the very same angle argument creates one new ray to follow, which cannot extend backward through its starting point because of the unbroken tile.

**Why the paths terminate.** A transition at a split contact has at most one predecessor. Its unbroken tile fixes the supporting line, and the c-side of the transition fixes the incoming direction. Tracing back along that line determines the unique possible start, since every new ray begins where backward extension is blocked. The board transitions have no predecessor. In a finite tiling a path from the board therefore cannot cycle, and two such paths cannot merge at an intermediate transition.

**Counting terminal blocks.** Every path ends at a common break. Its final segment has J consecutive c-edges on one side and ℓ edges of length a, k of length b and n of length c on the other, with ℓ+k positive. The two sides start at a common vertex. After cancellation j = J−n. The segment has no internal common break, so it contains precisely

    (J−1) + (ℓ+k+n−1) = j+ℓ+k+2n−2

split contacts. Section 4 gives j ≥ t+1. Also ℓ+k ≥ 2t+1. Indeed if t+1 ≤ j ≤ 2t+1 then k = 2t+1−j, and ℓ+k increases with j from 2t+1 at j = t+1. For larger j use (ℓ+k)b ≥ jc ≥ (2t+2)c > (2t+1)b. There are therefore at least 3t split contacts in this segment.

At each point strictly inside a terminal segment there is an unbroken tile edge on at least one side. Only the line of that edge can pass through the point as an interface in both directions. On this line the nearest common breaks in the two directions delimit the segment uniquely. Consequently distinct terminal segments have disjoint relative interiors. A terminal segment can be reached in at most two orientations. The six or more initial transitions consequently give at least three distinct terminal segments. This proves the bound.

For any fixed limit on the number of split contacts, this excludes all sufficiently large members of the family under that limit. **Unrestricted nonexistence for the whole family remains open in this argument.** The bound applies to 5–19–21 at side 105, where it requires at least 18 split contacts. For 3–7–8 it applies at side 24, whereas the 96-piece problem has side 48.
