# A proposed classification of six equal convex polyiamonds in a regular hexagon

**Computer-assisted result for review.** Let Hₙ be the regular hexagon of side n on the triangular lattice. Partition it along lattice edges into six convex unions of elementary triangles of equal area. Identify layouts under the twelve symmetries of the board and ignore piece labels. Count a shape and its mirror image as congruent.

The calculation below gives **18 normalized layouts in total**. Every one has a repeated shape. The maximum of five distinct shapes occurs in exactly two layouts, both first appearing at n = 24. In each of them the repeated pair consists of parallelograms with sides n and n/2.

| Side n | Layouts up to symmetry | Placements on a fixed board, pieces unlabelled | Maximum distinct shapes |
|---|---:|---:|---:|
| Odd | 1 | 1 | 1 |
| Even and not divisible by 12 | 14 | 104 | 2 |
| Divisible by 12 and not by 24 | 15 | 116 | 3 |
| Divisible by 24 | 18 | 152 | 5 |

This is the convex lattice problem in [Érika Roldán, *The Sophie Taeuber-Arp Problem*, v1](https://arxiv.org/abs/2612.12915v1), Question 10.1. The earlier reductions use her cap and network observations. The six-piece argument is independent of the proposed five-piece result. It does not settle existence with more than six pieces or arbitrary straight cuts off the lattice. The proof relies on code and exact computer algebra and has not been independently reviewed.

## Coordinates

Use axial coordinates on the basis (1,0), (1/2,√3/2), with

    Hₙ = { (u,v) : |u|, |v|, |u+v| ≤ n }.
    D₀,…,D₅ = (1,0), (0,1), (−1,1), (−1,0), (0,−1), (1,−1).

Write [P,Q] for the determinant in these coordinates. Summing [P,Q] around an oriented counterclockwise polygon measures area in elementary triangles. The board has area 6n², so each piece has area n². After dividing lengths by n, every area becomes 1 and every vertex has rational coordinates. Conversely a rational layout scales to the lattice at all multiples of the least common denominator of its vertices.

## 1. A complete cut forces repetition

By the cap formula, a chord of length c cutting off the smaller side with j pieces gives c²−n² = jn², for j = 1, 2 or 3. The first two are impossible by irrationality of √2 and √3. Thus c = 2n and the cut is central. Consider the half

    T = { 0 ≤ v ≤ n,  −n ≤ u ≤ n−v }.

Its partition into three must contain a complete cut of T or consist of a single Y. Indeed, the angle count in Lemma 3.1 applies verbatim to this convex trapezoid. The outer corner turns still sum to a full turn and the boundary still needs at least three interface ends by convexity. Hence there is at most one interior junction, of degree three. A T-junction gives a complete cut.

### A straight cut in the half

A cut parallel to the bases would give an upper trapezoid of area (2n−h)²−n² equal to n² or 2n², impossible. Reflection exchanges the other two lattice directions, so take u = c. If c ≥ 0 the right triangle has area (n−c)², forcing c = 0. If c ≤ 0 the left parallelogram has area 2n(n+c), forcing c = 0 or −n/2.

* For c = 0 the other two pieces bisect an n by n parallelogram. Two convex pieces split it along a straight line. Every such bisector passes through the center, since the parallel line through the center bisects and area varies strictly with offset in the interior. A half-turn exchanges the pieces.
* For c = −n/2 the remaining region is 0 ≤ v ≤ n, −n/2 ≤ u ≤ n−v. A parallel bisection at width w would require w²−(n/2)² = n², impossible. Reflection in this trapezoid exchanges the other two directions, so take u = d. For d < 0 the left area is 2n(d+n/2) < n². For d ≥ 0 the right area is (n−d)², forcing d = 0. This produces another parallelogram with sides n and n/2.

### A Y in the half

Reflect T if necessary so that the three directions are (1,0), (−1,1), (0,−1). Write (p,q) for the junction, 0 < q < n, and r = p+q. The sector below the horizontal ray has u ≥ p and v ≤ q. Its area is

    2(n−p)q − q² = 2(n−r)q + q² = n².                 (1)

The upper sector has v ≥ q and u+v ≥ r. Its area is

    2(n−r)(n−q) − max(−r,0)² = n².                   (2)

To see the correction, the left endpoint of a horizontal slice is max(−n,r−v). For r < 0 the left edge of T trims a triangle of side −r from the upper sector.

If r < 0, put t = −r. Equation (1) gives 2q < n and containment gives 0 < t ≤ n−q. The left side of (2) is then at least 2n(n−q) > n². If r ≥ 0, eliminate n−r from (1) and (2) to get

    q³ + n³ = q²n + 2qn².

Modulo two, the only possible pair is q and n both even. Dividing both by two preserves the equation, giving an infinite descent. This rules out a Y and finishes the chord argument.

### Counting all layouts with a chord

Work at side 2. Up to reflection of T a cut at u = 0 leaves a parallelogram whose three possible lattice bisectors are u = −1, v = 1 and u+v = 0. For the cut u = −1, the two possible second cuts are u = 0 and its reflection in the remaining trapezoid, u+v = 1. The first duplicates one of the preceding subdivisions. Reflect all four choices in T by (u,v) ↦ (−u−v,v). Removing duplicates gives six upper halves. Join any two, turning the second by 180°. The 36 ordered choices give 11 orbits under board symmetries. One scales down to side 1, and the other ten require even side.

## Network conventions for the remaining cases

The interfaces consist of segments between interior junctions or from junctions to the boundary. Subdivide at all junctions, including straight continuations through a T. An interior junction of degree k has k incident pieces, 3 ≤ k ≤ 6, with cyclic gaps between rays of at most 180°. A complete chord, including one subdivided at junctions, has already been handled. The interior graph is simple. Count exits with multiplicity, so two rays meeting at a point on the board boundary count twice.

For completeness, in units of 60° each tile contributes six turns. At an interior junction they sum to 3(k−2). At a boundary point each exit contributes three extra turns beyond the board's own turn. This proves the angle identity below, as in Roldán's Lemma 3.1. The identity also applies to the convex trapezoid used above. With three or more tiles, at least three exits are necessary. Otherwise at most two convex pieces cover the boundary in one arc each, and the convex hulls of those arcs cover the whole polygon.

## 2. The interior graph is connected

Use V for the number of interior junctions, E for the number of edges between them, and b for the number of exits to the board boundary, counted with multiplicity. With complete cuts excluded, each exit comes from an interior junction. Lemma 3.1 and the degree sum give

    b + Σ(deg−2) = 10,       E = V+5−b,       V ≤ 10−b.

Each component, together with its exit segments, lies in the convex hull of its boundary endpoints. For any generic linear functional the maximum on the finite network occurs at a boundary endpoint. At an interior maximum all incident edges would lie strictly in one open half-plane, leaving an angular gap greater than 180°. Convexity forbids this. Taking limits gives the hull assertion. Every component therefore has at least three distinct boundary endpoints, since a segment cannot contain a junction of degree at least three.

Each component costs at least four in the angle count. If disconnected there can be just two, and one costs at most five. For a component with v vertices and e interior edges the cost is 2b_component + 2e − 2v, hence even. Cost four means exactly three exits and one degree-three junction. It must be a Y since a T gives a full chord. The rest of the network lies in one sector of this Y. Normalize to side 1. Rotate or reflect the isolated Y so the intact sectors at (p,q) are

    U = H₁ ∩ {u ≥ p, v ≤ q},     W = H₁ ∩ {u ≤ p, u+v ≤ p+q}.

Reflection (u,v) ↦ (−u,u+v) takes W to H₁ ∩ {u ≥ −p, v ≤ p+q}. For p > 0 this strictly contains U, and for p < 0 it is strictly contained in U. Strictness in area follows locally at the interior apex or its reflection. Thus p = 0. At q = 0, U has area 2. Its area is strictly increasing with q and for q ≤ 0 equals 2(1+q), so q = −1/2.

Both rays bounding the third sector have length 1, ending at (1,−1/2) and (−1,1/2). The tile at the apex in this sector contains both full rays because the junction is isolated. By convexity it contains the triangle they span. Its area is already 1. Equality would force the tile to be this triangle, but the side vector (−2,1) is not parallel to any lattice direction. This rules out a disconnected network even when repetitions are permitted.

## 3. Three exits are too few

For a connected graph the number of bounded faces of the interior graph is E−V+1 = 6−b. These faces are whole pieces, since no edge from a junction to the board boundary can enter a bounded face. If b = 3, three such pieces have total area 3n². They lie in the triangle of the three exit points by the hull argument, and strictly away from its board-boundary vertices. They therefore occupy strictly less than the area of the triangle.

But any triangle in the board has area at most 3n². For points P and Q in the board, |det(P,Q)| ≤ n² by maximizing separately over the six vertices in each variable. Sum the three determinants in cyclic order. This eliminates b = 3.

Thus 4 ≤ b ≤ 6. The upper bound on V is 10−b. Simplicity gives V ≥ 4 if b = 4 and V ≥ 3 if b = 5. When b = 6, one vertex would have opposite rays. With two vertices each would have three exits, one from each opposite pair of directions. Both would extend the common edge, giving a complete chord. This leaves the eight rows of the search table below.

## 4. Enumerating the interior graph and faces

For each (b,V), `six_networks.py` enumerates connected simple graphs with E = V+5−b edges, taking one per vertex relabelling. Choose total degrees kᵢ between the greater of three and the internal degree, and six, with sum 2E+b. Assign a direction to each edge, imposing the reverse direction at the other end, then add distinct exits up to each kᵢ. Allow precisely the local direction sets with gaps at most three units of 60°. Reject any continuous straight path between boundary ends. To remove symmetries fix the first edge east, reflect the first nonhorizontal direction into the upper half-plane, and take lexicographic minima under graph automorphisms and the remaining board symmetries. These steps need only retain a representative of every actual layout. Nonrealizable patterns may pass.

Walk each face with the face to the left. At a junction take the clockwise predecessor of the direction back to the incoming point. Start an external walk inward from an exit and stop at the next exit. Walk unused directed edges as closed inner faces. An inner face has total turn six. Each external walk contributes just one boundary arc, possibly of length zero. To see this, collapse the board boundary to one vertex on a sphere. Its deletion leaves the interior graph connected, so this vertex cannot occur twice on a face walk. Equivalently, joining any two exits through the connected interior graph gives a separating curve between the boundary intervals on opposite sides. The successor relation around the boundary is a single cyclic order, even for coincident ends, which retain their local order.

Let T be the sum of turns along the junctions of an external walk, each 0, 1 or 2. Let r be the outgoing ray direction at its end and d the outward direction of the starting ray. For an outward ray i from P set

    δᵢ = [Dᵢ,P],   aᵢ = [P,Dᵢ₊₁],   Lᵢ = 1−aᵢ−max(δᵢ,0).

The ray hits the board at Qᵢ = P+LᵢDᵢ with perimeter coordinate i+δᵢ modulo six, starting at D₀. Indeed P = aᵢDᵢ + δᵢDᵢ₊₁ and the hit lies on one of the two sides adjacent to Dᵢ.

The counterclockwise boundary arc from Qᵣ to Q_d has length

    ℓ = g + δ_d − δᵣ,     g = 3−T.

Lift the direction indices so that the perimeter coordinates give the actual arc. For a positive arc its first side has direction floor(r+δᵣ)+2 and its last has direction ceil(d+δ_d)+1. The turns from the outgoing ray through the arc to the inward ray telescope to d+3−r. Adding T gives six, so d−r = 3−T. For a zero arc the two distinct outward directions differ by one unit in the lift, since both offsets are strictly between −1 and 1. Convexity at the shared exit forces d−r = −1, giving the same formula. Consequently T ≤ 4. A walk with T = 0 would itself be a chord.

## 5. Bounding the face areas before elimination

For each junction P maintain intervals for the six signed coordinates

    sᵢ(P) = [Dᵢ,P] = (v,−u,−u−v,−v,u,u+v)ᵢ.

Opposite coordinates are negatives and sᵢ = sᵢ₋₁+sᵢ₊₁. For an edge from P to Q in direction i, sᵢ(P) = sᵢ(Q) and sᵢ₋₁(P) < sᵢ₋₁(Q). Propagate these bounds. Every actual tile is exactly the intersection of the board and the left half-planes of its directed interface edges, by convexity. A directed edge in direction i through P imposes sᵢ ≥ sᵢ(P). Collinear subdivisions have the same support. Missing directions retain the board bound −1.

For any fixed bounds, this intersection is a rectangle in (u,v) clipped between two lines of constant u+v. Translate the rectangle to [0,w] × [0,h]. The area below u+v = t is

    B(t) = t₊² − (t−w)₊² − (t−h)₊² + (t−w−h)₊²,     x₊ = max(x,0).

Subtract the two B values for the strip, using zero for an empty region. Since every constraint is a lower bound, choosing all lower endpoints gives an outer area bound and choosing all upper endpoints gives an inner one. Reject a box only if the target is excluded. The same test with one support at its midpoint can discard half its interval. Bisect a widest remaining interval and explore both closed halves.

`six_filter.cpp` uses integer endpoints in units of 1/2²⁰ and exact signed 64-bit area arithmetic. The box interiors are continuous. In a strict comparison the code rejects when the lower endpoint is at least the opposite upper endpoint. It never assumes a minimum positive edge length. At width at most four grid units it retains **every** sign combination of the exit offsets still possible, including both signs at zero. A safety limit would retain all signs, and was never needed. Stopping earlier could add extra systems, but cannot lose a rational layout. The grid is not a denominator bound.

## 6. Exact rational solution

The internal edges impose E linear equations on 2V coordinates. Eliminate pivot variables over the rationals. In the retained patterns the rank is E, leaving at most five variables, each an actual junction coordinate strictly between −1 and 1.

For each external face sum [P,Q] along its internal path in walking order. Add

    g + Fᵣ − F_d,      Fᵢ = δᵢ(aᵢ−2+max(δᵢ,0)).

Indeed the arc contributes ℓ to the determinant sum and the outgoing ray contributes −Lᵣδᵣ, with the opposite sign on the inward ray. For an inner face take its cyclic determinant sum. With signs fixed all equations are at most quadratic. Subtract one from each area and drop one equation after checking that the sum is identically zero.

`six_solve.py` computes a graded reverse lexicographic Gröbner basis over the rationals. Each ideal is either the unit ideal or zero-dimensional, checked by pure powers among the leading monomials. In the second case let Mᵢ be multiplication by coordinate i on the finite quotient algebra in its standard monomial basis. Evaluation at any solution gives a nonzero linear functional since it sends 1 to 1. It is a left eigenvector of Mᵢ with eigenvalue equal to the coordinate. Thus every rational solution belongs to the Cartesian product of the rational roots of the characteristic polynomials. Test those tuples in the original equations, check strict interiority, positive lengths, offset signs and arc lengths, and reconstruct the faces. The code checks determinant areas, convexity and separation. No positive-dimensional system or unresolved branch remained.

`six_crosscheck.py` reconstructs the external polygons explicitly from sign-selected exit points and intervening board vertices and checks the shoelace equations. It drops the other end equation, reverses the variable order, switches from F5B to Buchberger, and extracts roots by factoring the characteristic polynomials. Both runs give identical output. They share the graph and box stages, the linear reduction, some geometric checks and SymPy.

| Exits b | Junctions V | Patterns | After bounds | Sign systems | Layouts |
|---:|---:|---:|---:|---:|---:|
| 6 | 3 | 62 | 7 | 141 | 1 |
| 6 | 4 | 399 | 107 | 907 | 2 |
| 5 | 3 | 4 | 0 | 0 | 0 |
| 5 | 4 | 129 | 4 | 16 | 0 |
| 5 | 5 | 525 | 162 | 274 | 4 |
| 4 | 4 | 3 | 0 | 0 | 0 |
| 4 | 5 | 48 | 4 | 16 | 0 |
| 4 | 6 | 180 | 21 | 69 | 0 |
| **Total** | | **1,350** | **305** | **1,423** | **7** |

## 7. Verifying the catalogue

`six_catalogue.py` tests every representative at its least scale. It checks the permitted edge directions, strict convexity after removing collinear vertices, containment, and exactly one owner for every elementary triangle center. Since all edges follow grid lines, this checks coverage and disjoint interiors. For congruence it compares vertex distance matrices under cyclic order and reversal, using squared length x²+xy+y². Board orbits are obtained by comparing unordered lists of vertex sets under all twelve board symmetries. These checks independently confirm the examples, not exhaustion of the search.

| Source | Minimum side | Orbits | Distinct shapes in each |
|---|---:|---:|---:|
| Central chord | 1 | 1 | 1 |
| Central chord | 2 | 10 | 2 |
| Chordless tree | 2 | 3 | 1 |
| Chordless with one cycle | 12 | 1 | 3 |
| Chordless with one cycle | 24 | 1 | 3 |
| Chordless with one cycle | 24 | 2 | 5 |

The last two examples have area 576 per tile. Letters repeated within an example mark congruent pieces. Vertices are in cyclic axial order.

### Layout 17

    A1   (-12,-12) (-12,12) (-24,24) (-24,0)
    B2   (17,-24) (-1,-6) (-12,-6) (-12,-12) (0,-24)
    A3   (-24,24) (-12,12) (12,12) (0,24)
    C4   (24,-6) (-1,-6) (17,-24) (24,-24)
    D5   (12,12) (4,12) (4,-6) (24,-6) (24,0)
    E6   (-12,-6) (4,-6) (4,12) (-12,12)

### Layout 18

    A1   (-18,-6) (-7,-6) (-7,12) (-24,12) (-24,0)
    B2   (16,-24) (-2,-6) (-18,-6) (0,-24)
    C3   (-24,12) (0,12) (0,24) (-24,24)
    D4   (24,-12) (18,-6) (-2,-6) (16,-24) (24,-24)
    C5   (0,24) (0,12) (24,-12) (24,0)
    E6   (-7,-6) (18,-6) (0,12) (-7,12)

## 8. Independent fixed-size search and reproducibility

`six_lattice.cpp` uses a different representation. Enumerate all tight bounding parallelograms of integer widths w,h ≤ 2n, trimmed at the two opposite corners by triangles of integer sides a,b ≤ min(w,h). Retain 2wh−a²−b² = n² and w+h−a−b ≤ 2n. Every convex lattice tile has this description by taking extrema of u,v,u+v. At each stage choose an uncovered convex corner of the remaining region. Such a corner exists at a board or tile vertex, since the outer boundary of a component has positive total turn. If several regions touch at a point, consider each angular sector separately. The first elementary triangle in a 60° or 120° uncovered sector must belong to a tile with a corner there. Try all such shapes translated to that corner, keeping only those contained in the board and separated from the existing tiles. Separation along one of the three axes is necessary and sufficient by the separating axis theorem for convex polygons. Six such tiles cover by area.

For every n from 1 to 60 the full sets of placements agree with the catalogue after scaling and applying the board symmetries. This comparison uses neither junction patterns nor the polynomial solver. It cannot exclude a new layout whose first admissible side exceeds 60. The all-n claim depends on Sections 1–6.

### Running the files

Use a fresh directory with Bash, Python 3.10 or newer, SymPy 1.14.0 and a C++17 compiler named g++. Leave assertions enabled. Run

    bash run-six.sh

The script regenerates the networks, interval bounds, solution log, coordinate catalogue and fixed-side comparisons. It compares both algebra computations and stops on failure. The supplied HTML is a self-contained view of the saved catalogue. A clean run on four cores took about 65 seconds. The text log lists the network index for chordless layouts. Indices are zero-based in `networks.jsonl` and catalogue layout numbers start at one.

The most useful remaining review would check the network enumeration and interval pruning independently, since both unbounded algebra runs use them. A second proof of the all-n claim or a separately implemented graph generator would be valuable.
