# Five equal areas in a triangular-lattice hexagon

**Proposed computer-assisted result, for review.** If a regular hexagon of integer side n is partitioned into five convex polyiamonds of equal area, two of the pieces are congruent. In fact the calculation gives two parallelograms of side lengths n and 3n/5. Thus a perfect partition needs at least six pieces. This last deduction uses the exclusion in the preprint of two, three and four by [Érika Roldán, *The Sophie Taeuber-Arp Problem*, v1](https://arxiv.org/abs/2612.12915v1), Corollary 7.5.

Here a polyiamond is a union of unit triangles of the same triangular lattice. Congruence includes reflection. The claim leaves the question for six or more pieces open. The argument uses exact computer algebra and has not been independently peer reviewed or formally verified. No claim of priority is made.

**Stronger classification suggested by the same calculation.** Up to symmetries of the board and ignoring piece labels, there are exactly five normalized rational layouts. The number available at integer side n is zero if 35 does not divide n, one if 35 divides n but 1120 does not, and five if 1120 divides n. This counts equal-area partitions with repetitions allowed. See Section 6 for the separate geometric checks.

## 1. Why the problem can be finite

Divide all lengths by n. Use coordinates in the basis (1,0), (1/2,√3/2) of the Euclidean plane, writing a point as (u,v) in that basis. Then

    H = { (u,v) : |u|, |v|, |u+v| ≤ 1 }.

Measure areas in unit equilateral triangles of the rescaled plane. The hexagon has area 6 and the target is 6/5. All vertices are rational. Conversely, rational vertices with edges in lattice directions can be scaled to a lattice partition. The only allowed unit directions, counterclockwise, are

    D₀=(1,0), D₁=(0,1), D₂=(−1,1), D₃=(−1,0), D₄=(0,−1), D₅=(1,−1).

Indices are modulo six unless explicitly lifted to integers. Let [P,Q] be the determinant in these coordinates. The sum of [P,Q] over consecutive vertices of a counterclockwise polygon already gives area in these units.

**There is no complete chord in the interfaces.** Even if a straight cut is subdivided by several junctions, its smaller side must contain exactly one or two pieces. For a chord of length x the smaller cap has area x²−1 by Roldán's Lemma 2.2. Thus x² is 11/5 or 17/5. Neither is a rational square.

**There is no triangular piece.** It would be equilateral, with squared side 6/5. In particular, there is no three-cycle of interior edges. Its three angles would each be 60°, so no other edge can leave a vertex into the triangle. Nor can an interface component be trapped strictly inside that triangle. At an extreme junction of any such component, a generic linear functional is strictly smaller along all incident edges, leaving an angular gap greater than 180°, contrary to convexity.

## 2. Classify the networks

Use Roldán's network definition in Section 3. Nodes away from the boundary are junctions of degree at least three. Each edge is straight and contains no junction in its interior. Two collinear edges meeting at a junction are separate edges. Let V count the interior junctions, E the edges between them, and b the ends on the boundary, counted with multiplicity. There are no boundary-to-boundary edges. Lemma 3.1 and the degree sum give

    b + Σ(deg−2) = 8,     Σ deg = b+2E,     E = V+4−b.
    b ≥ 3,    V ≤ 8−b.

The internal graph is simple, planar and triangle-free. These facts leave the following cases.

* **b = 3.** Here E = V+1 and V ≤ 5. The triangle-free planar bound E ≤ 2V−4 for V ≥ 3 leaves only V = 5 and E = 6. The sole such graph is K₂,₃. For example, a vertex of degree three has three independent neighbors and the fifth vertex must join all three. Degree four would give at most four edges. The graph consists of three two-edge paths with common ends. In the plane its two bounded faces share a whole two-edge path. Distinct convex pieces cannot share a bent path, since their intersection is convex with empty interior. A straight shared path leaves no room for the required third edge at its middle vertex. The bounded faces cannot contain edges to the board boundary. Thus this case is impossible.
* **b = 4.** E = V ≤ 4, so the graph is a four-cycle and every vertex has degree three. The interior is a quadrilateral. A straight angle would reduce it to a forbidden triangle. Every vertex sends one ray to the boundary.
* **b = 5.** E = V−1 and V ≤ 3. The graph is a tree. A single degree-five junction contains opposite rays, giving a chord. Two vertices have degrees three and four. Three vertices form a path of three degree-three junctions.
* **b = 6.** E = V−2 with V ≤ 2 forces two isolated degree-three junctions. Each has three rays to the boundary. A T would give a chord, so both are Y junctions. One lies in a sector of the other and its rays cannot cross that sector's interfaces. Hence two sectors of the first Y are untouched. Their areas are equal, so they are congruent by Roldán's Lemmas 4.5 and 4.7. More explicitly, put these two sectors in the roles of W₂ and W₃ in Section 4, using a symmetry of H. Their apex has cube coordinates (0,q,−q). Their common area is 2(1+q)−max(q,0)² by Proposition 4.2. Equating this to 6/5 gives q = −2/5. In axial coordinates one sector is the rectangle in coordinate space 0 ≤ u ≤ 1, −1 ≤ v ≤ −2/5, a parallelogram in the Euclidean plane. The other is its reflection. In fact this disconnected case cannot occur. The two pieces occupy the entire two adjacent sides v = −1 and u+v = −1, plus a length 3/5 along each neighboring side (u = 1 and u = −1). The two untouched sectors of the other Y must do the same on another pair of sides. Between these two pairs in either cyclic direction, a gap of zero sides would cause overlap, and a gap of one side would require 3/5 + 3/5 ≤ 1. Thus at least eight sides would be needed. Overlap along an outer boundary interval is impossible for interior-disjoint positive-area convex pieces.
* **b ≥ 7.** The formula for E would make it negative.

Only the connected paths and four-cycle require computation.

## 3. Enumerating the directions

For the two-vertex path orient the edge from degree three to degree four. For the three-vertex path start at a leaf. Rotate the first edge to direction 0. The next edge, when present, has direction 0, 1 or 2 after allowing reflection. Direction 3 would retrace the first edge. Use unknown first vertex (X,Y) and unknown successive positive lengths A and, when present, B.

At each junction list all distinct ray directions including the required internal edges, with successive cyclic gaps at most three units of 60°. Opposite external rays or a straight path extended at both ends would give a chord. In a four-cycle use counterclockwise traversal. The four turns must be two ones and two twos, so up to cyclic order they are (1,2,1,2) or (1,1,2,2). Set the first direction to 0 and use X,Y,A,B as before. Closure determines the remaining lengths by two linear equations. At each vertex choose one extra direction outside the central polygon with both exterior gaps at most three. Discard any side extended to the boundary at both ends.

These choices overcount. No claim of geometric realizability is needed for a pattern to be tested.

## 4. The external face area formula

Each external face runs out along one ray i, follows the hexagon boundary counterclockwise, comes back along ray j, then follows internal edges back to its start. The boundary arc can have zero length if the two rays meet at the boundary. To see why there is just one arc per external face, collapse the boundary circle to one vertex on a sphere, preserving the order of the ends. The internal graph is connected after that vertex is removed. In fact for both paths and the cycle the resulting plane multigraph has no cut vertex, since every interior vertex has a boundary ray. The faces through the collapsed vertex each use it once. The cycle also has an inner face.

For an external ray in direction d from P, write

    δ = [D_d,P],     a = [P,D_(d+1)],     P = a D_d + δ D_(d+1).
    L = 1−a−max(δ,0),     Q = P + L D_d.

Then Q is its exit point. As P is interior, |δ| < 1. The boundary parameter of Q, measured in units of side length with D₀ at zero, is d+δ modulo six. This follows immediately on the two sides adjacent to D_d. The determinant along the ray is [P,Q] = −Lδ. Put

    F = [P,Q]−δ = δ(a−2+max(δ,0)).

**Choosing the lift.** Trace the interior chain from ray i to ray j by taking the next counterclockwise direction at each junction, starting from the direction toward the preceding point. Let g be the sum of the traversed sector angles in units of 60°, minus three per internal edge traversed. The actual counterclockwise boundary length between exits is

    ℓ = g + δ_j − δ_i.

To check the multiple of six in this formula, the turns at the interior junctions along the returning polygon boundary sum to 3−g. Lift the two direction indices to integers d_i,d_j so that the boundary parameters differ by the actual boundary length. For a positive-length arc the first side has direction floor(d_i+δ_i)+2 and the last has direction ceil(d_j+δ_j)+1. The two end turns, together with the intervening turns along the hexagon, telescope to d_j+3−d_i. The total turn is six, giving d_j−d_i = g. For a zero-length arc the lifted indices differ by at most one because |δ| < 1. The two rays are distinct, and convexity forces the turn from the outgoing ray to the reversed incoming ray to be two units, hence d_j−d_i = −1 = g. In particular g < −1 is impossible.

Each unit of boundary length contributes one unit of determinant sum. The face area is consequently

    g + F_i − F_j + Σ [P_next,P_previous],

where the last sum uses the internal path traced from i to j, with determinants reversed because the face returns along it. This is the expression in the program. Set each area equal to 6/5. For the path the five equations sum to a tautology, leaving four. For the cycle the four exterior areas determine the fifth by subtraction.

## 5. What the code verifies

Run `python five_hexagons.py 4` with SymPy 1.14.0 and assertions enabled. The last argument is the number of worker processes. The output records surviving parameters in order X,Y,A,B. All computations use exact rational arithmetic.

The sign of each δ selects a quadratic expression for F. Both signs are allowed at zero. For each branch the program computes a lexicographic Gröbner basis over the rationals. It asserts that the ideal is either the unit ideal or zero-dimensional. Starting at the last variable it extracts all rational roots of a nonzero univariate basis polynomial, substitutes each, and repeats. Every rational solution must occur on one of those branches. An unresolved branch stops the program. Bounds on the variables follow from strict interiority and from the diameter two. The program checks the original equations, offset signs and remaining lengths. It reconstructs polygon vertices, rechecks areas by determinants and detects the repeated parallelograms by side lengths, parallel lattice directions and coincident diagonal midpoints.

| Interior graph | Direction patterns | Polynomial systems | Surviving parameter tuples |
|---|---:|---:|---:|
| Two-vertex path | 4 | 128 | 0 |
| Three-vertex path | 148 | 4,736 | 8 |
| Four-cycle | 27 | 432 | 6 |
| **Total** | **179** | **5,296** | **14** |

Tuples are counted per pattern, merging the two signs of a zero offset. They need not be inequivalent tilings. Every survivor has at least two congruent parallelograms of sides 1 and 3/5. The computation has no side-length or denominator cutoff. It relies on the network reduction, the implementation and SymPy's polynomial routines. Independent verification would be especially useful for the face enumeration and lift in Section 4.

## 6. From tuples to actual layouts

Run `python classify_five.py five-check.txt` after saving the first program's output in five-check.txt. The classifier reconstructs the polygons and checks convexity, permitted edge directions, containment, exact areas and pairwise separation by supporting lines. Together these give coverage. It then removes duplicate layouts by sorting vertex sets within each polygon and polygons within each layout, and taking the lexicographic minimum over the twelve board symmetries. For single pieces, also translate the first sorted vertex to the origin before comparing. All congruences are detected because a congruence must take a lattice edge direction to a lattice edge direction. Collinear subdivision points have already been removed.

The least admissible side of a layout is the least common multiple of all reduced axial coordinate denominators. At precisely the multiples of that side, all vertices are lattice points. Each edge then follows a lattice line, making every polygon a union of unit triangles. The file five-layouts.txt gives every representative in its minimum scale.

| Layout | Network | Least side | Distinct shapes |
|---|---|---:|---:|
| 1 | Straight path | 35 | 3 |
| 2 | Bent path | 1120 | 4 |
| 3 | Bent path | 1120 | 4 |
| 4 | Cycle with central parallelogram | 1120 | 4 |
| 5 | Cycle with central trapezoid | 1120 | 4 |

A direct construction for side 35 uses three collinear interior junctions (−18,−14), (−3,−14), (14,−14). Along v = −14 draw from the left boundary to the last junction. Extend a ray in direction D₁ from each junction to the boundary. From the last junction also extend a ray in direction D₅. The areas are 1470 each. The two congruent parallelograms have sides 35 and 21, another has sides 49 and 15, and the two pentagons are related by a half-turn. Thus the construction half of the divisibility criterion is elementary.

## 7. A concrete near miss

For n = 1120 the following five polygons, in cyclic axial coordinates, each have area 1,505,280 in original unit triangles.

    A   (−1120,672) (−1120,0) (0,−1120) (0,−448)
    A′  (0,−448) (0,−1120) (1120,−1120) (1120,−448)
    B   (544,−448) (1120,−448) (1120,0) (223,897) (223,−127)
    C   (223,897) (0,1120) (−1024,1120) (223,−127)
    D   (−1024,1120) (−1120,1120) (−1120,672) (0,−448) (544,−448)

A and A′ have side lengths 1120 and 672. C is a non-parallelogram trapezoid. B and D are pentagons with different side-length multisets. This gives four distinct shapes among five equal-area pieces. It shows that the proposed obstruction is sharp in the number of distinct shapes.
