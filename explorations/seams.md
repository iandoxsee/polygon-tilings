# At least 62 split contacts for 160 scalene triangles

**Proposed computer-assisted result.** Suppose 160 congruent triangles with sides 5, 8 and 7 tile an equilateral triangle of side 80. Allow reflections and arbitrary partial edge contacts. At least **62** points in the interior of one tile edge must separate edges of different tiles on the opposite side. Existence with 62 or more such points remains open here.

![The same length 21 divided into three sevens and into 5,8,8 with four splits](../guide/contacts.svg)

The [earlier counting argument](contacts.md) gave 58. The key additional restriction is that a tiling with few splits has very few places to break certain local rules. In two of the cases below, **all violations must lie on one straight line**. The search can discover this line as soon as the first violation occurs.

## 1. Signs and directions

Write α, β, γ for the angles opposite 5, 8, 7 respectively. Then γ = 60°, α+β = 120°, and 2 cos α = 11/7. Since a rational algebraic integer is an integer, α is an irrational multiple of 180°. In particular a sum of tile angles equal to a rational number of degrees must contain equally many α and β angles.

Use signed directions as in [the Bonfioli project](https://github.com/ElVec1o/erdos634_primes_and_N200). Orient the board and each tile counterclockwise, with a board edge at angle zero. Every tile edge has direction 60°u + kα for integers u,k. This propagates from the board across shared segments, since a generic segment joining two tile interiors avoids all vertices. Irrationality makes k and u modulo six unique. Give each directed edge sign (−1)^u and parity k modulo two. Reversing a direction negates its sign and preserves parity.

On one tile the 5 and 8 edges have the same sign σ and parity p, and the 7 edge has the opposite sign and opposite parity. Indeed the turn at their common γ corner is 120°, and the other turns are 180°−α and 60°+α. The boundary edges all have positive sign and even parity. Summing signed lengths separately by parity cancels the interiors. With Tₚ the sum of σ for tiles of parity p,

    13T₀ − 7T₁ = 240,    13T₁ − 7T₀ = 0,
    T₀ = 26,             T₁ = 14.

## 2. Counting exceptional blocks

Cut a straight internal interface only at points where edges on both sides end. Each resulting block comprises whole edges on both sides. An unbroken edge would force continuation at a putative end of a maximal interface. At every interior division within a block one edge is unbroken, so the point counts as one split and cannot be a split on any other line. Thus a block with s splits uses s+2 edges. A partial contact means two edges overlap in positive length without matching whole. Its two edges belong to the same block with s > 0.

On a block let x,y be the signed counts of 5,8 and z **minus** the signed count of 7. Opposing directions have opposite signs, so

    5x+8y = 7z,   s ≥ |x|+|y|+|z|−2,   s ≡ x+y+z modulo 2.

The quantities

    D = (7s−10x−9y)/14,    E = (7s−2x−13y)/14

are nonnegative integers. For integrality use the congruence above and y ≡ 2x modulo 7. Moreover D−E = 2(y−2x)/7 is even. For nonnegativity, substituting the lower bound on s and using |z| ≥ z bounds the numerators below by 2|x|+6|y|−14 and 10|x|+2|y|−14 respectively. The [checker](seam-search.js) tests |x|,|y| ≤ 7 for the remaining cases, including possible equalities. If x=y=0 a split gives D,E > 0.

At equality with s > 0 there can be no extra cancelling pair of like lengths, since s must attain the edge-count lower bound. The same short check gives x,z ≥ 0 at D=0 and y,z ≥ 0 at E=0. This gives two rules for partial contacts.

* **D rule.** No positive 7, no negative 5 and no two equal lengths.
* **E rule.** No positive 7, no negative 8 and no two equal lengths.

Any violation forces the corresponding integer to be at least one.

## 3. The three searches

Describe each board side by counts (i,j,k) of edges of lengths 5,8,7. Then 5i+8j+7k = 80 and i,j ≥ 1. Indeed along that side there are i+k instances of β and j+k of α. The board corners must be γ, and neither α nor β can occur twice at a straight junction, by irrationality and α+β = 120°. Each count along a side is therefore at most i+j+k−1.

Let I,J,K be the boundary totals. The odd blocks have total triple (14,14,26), and the even blocks have (x,y,z) = (26−I,26−J,14+K). Thus the overall minimum given by the inequalities is

    38 + max(10x+9y, 2x+13y)/7.

Here 38 uses D on odd blocks. The total number of splits has the parity of I+J+K, since all 480 tile edges belong either to the boundary or to the internal blocks. Enumerating all boundary triples up to permutation leaves just these possibilities at or below 61 splits. Use X = (8,5,0), Y = (5,6,1), Z = (2,7,2).

| Boundary | Even x,y | Splits still possible | Search mode |
|---|---|---|---|
| X,X,Y | 5,10 | 58,60 | 60 |
| X,X,X | 2,11 | 59,61 | 61 |
| X,X,Z or X,Y,Y | 8,9 | 61 | 62 |

The mode numbers identify search relaxations. A mode need not equal the split count.

* **Mode 60.** The sum of D over all blocks is at most one. Using E instead on even blocks leaves the same total, since y=2x for the even totals. On each even block D and E are then equal, because each is zero or one and their difference is even. Require the D rule everywhere and also the E rule on even blocks, allowing violations on one common line.
* **Mode 61.** The sum of D on odd blocks and E on even blocks is at most one. Require just those respective rules, allowing violations on one common line.
* **Mode 62.** The sum of D over all blocks is zero. Require the D rule everywhere, with no exceptional line. The search additionally allows individual boundary contents (13,1,1), (10,2,2), (4,4,4) and (7,3,3). This only enlarges the search.

Each partial board side must fit componentwise in one of the triples allowed in that mode. We need no check that all three sides together have the right totals. For the first two modes the search stores the supporting line of the first violation and requires all later violations to be collinear with it. The actual exceptional block could be much shorter.

## 4. Exhaustion by empty sectors

Use the method of [the earlier triangle search](../scalene/argument.md#2-the-local-proof-rules). Start at the origin, placing the 8 horizontally by reflection symmetry. At any subsequent step choose an empty angular sector of size strictly between 0° and 180° whose two rays are supported by placed tiles or the board. In a completion the first tile in the sector has a vertex at the apex, since an interior point of a tile edge takes up 180°. Its first side must follow the starting ray. There are at most six choices of the two adjacent side lengths. For each require containment, interior disjointness and a remaining angle that is a sum of tile angles. The sums below 180° are enumerated by successive rotations from angle zero. Test the partial contacts and boundary limits above against each new tile.

A supported segment from the apex whose far end is blocked against extension on the side being filled must be filled by whole edges. Thus its length and the length remaining after a prescribed first edge must be sums of 5,7,8. This test is optional and is applied only with verified support and a barrier at the end.

The list of gaps in the program proposes where to branch. The function `license` checks the chosen query directly from the placed triangles, including queries rejecting a branch immediately. It checks support on both rays, the board's tangent constraints and absence of incident edge rays strictly inside the sector. Occupancy there is then constant and can be checked at the interior bisector. For any claimed blocked segment it sums the collinear supporting intervals clipped to the segment. Same-side supports have disjoint relative interiors. It requires a board barrier or a tile incident at the far endpoint extending into the side being filled. Hence the choice of search order and completeness of the proposed gap list are unnecessary for correctness. An absent query, failure of a check or a branch reaching 160 tiles aborts the program.

## 5. Arithmetic and replay

Use the basis 1, ω = exp(iπ/3) and scale M = 7⁷. The board vertices in these coordinates are (0,0), (80M,0), (0,80M). Each direction is stored as an integer vector of Euclidean length M. The rotation in `turn` uses the cosine rule and twice the tile area 20√3. All divisions producing directions are checked for exactness. This is an adaptive finite search. We need the scale only for the positions actually visited and the options actually checked.

For a directed unit vector represented by (x,y), the sign is positive precisely when x−y ≡ 1 modulo 3. Indeed ω²−ω+1 = 0 allows substitution ω = −1 modulo 3, M ≡ 1, and exp(iα) = (3+5ω)/7 maps to 1. For the parity, the reduced common denominator of the coordinates of ωᵘ exp(ikα) is 7^|k|. Modulo 7 the two roots of the relation for ω are 3 and 5. The numerator 3+5ω evaluates to a nonzero element at 3, and its conjugate to a nonzero element at 5. These evaluations remain nonzero under positive powers and multiplication by ωᵘ. Consequently the denominator exponent equals seven minus the common 7-adic divisibility of x and y.

All geometric integer calculations fit within the exact range of JavaScript numbers. Each component of a unit direction has magnitude below 2M, every placed point has both coordinates in [0,80M], and each dot product or determinant uses at least one unit direction. Even allowing an offset of 160M, 6·2M·160M is below 2⁵³. Clipped support totals are at most 80·2M². Rotations use smaller intermediates.

Run `node explorations/seam-search.js` from the repository root with a modern Node.js version. No packages are needed.

| Mode | Search calls | Deepest placement |
|---|---:|---:|
| 60 | 48,441 | 135 |
| 61 | 43,778 | 135 |
| 62 | 30,187 | 134 |

A completion would survive at least one mode and produce a surviving child at each branch. All branches instead terminate short of 160, giving the claimed bound. The geometric reductions and implementation remain open for independent review. This is a necessary condition only.
