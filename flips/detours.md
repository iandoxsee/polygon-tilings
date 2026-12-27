# Five triangles that have to move the wrong way

**Proposed counterexample and infinite family.** [Fernique and Sizova](https://arxiv.org/abs/2406.16402) ask in Conjecture 1 whether some triangle can flip towards its target elevation, fixing triangles already matched. They explicitly allow thin rhombi at both endpoints. In the pair below, **all three legal first flips increase Euclidean distance**, with nonpositive projection onto the desired displacement. None decreases triangular-lattice graph distance.

The same obstruction works at every positive integer scale m. The sum of the individual graph distances is 6m³. We prove any flip path takes at least 8m³ moves and exhibit a path of length 10m³. Thus the additional cost of coordinating the triangles is at least 2m³. These mixed endpoints are connected. For a disconnected pair see [the isolated tilings](README.md).

## 1. The two tilings

![The two tilings, with the same five labels in each](five.svg)

For i modulo 6, let Uᵢ and Vᵢ be unit vectors at angles 60i and 60i+30 degrees. Put O = 0. A U triangle with label Uᵢ is the translate of (O,Uᵢ,Uᵢ₊₁) by a V elevation. Similarly a V triangle with label Vᵢ is the translate of (O,Vᵢ,Vᵢ₊₁) by a U elevation. The reference triangles give exactly the projected positions defined by the lift. All labels are distinct.

| Triangle | Initial elevation | Target elevation | Only possible next elevation | Squared distance |
|---|---|---|---|---|
| U₂ | O | V₃ | V₁ | 1 to 3 |
| U₃ | O | V₃ | — | — |
| U₄ | O | V₃ | — | — |
| V₁ | U₃ | U₅ | U₂ | 3 to 4 |
| V₂ | U₄ | U₅ | U₃ | 1 to 3 |

In the following four-digit codes let U₆ = V₆ = O. Code ijkl is the parallelogram [Uᵢ,Uⱼ] + [Vₖ,Vₗ], the set of all pairwise sums of points on those segments.

* Initial quadrilaterals are 2312, 6561, 2361, 4563, 3462, 6261, 3423.
* Target quadrilaterals are 6212, 6512, 6223, 6523, 2323.

All seven initial quadrilaterals are thin rhombi. A legal first flip needs two along consecutive triangle edges with the same shift. The only such pairs are 6261 and 2361 at U₂, 2312 and 2361 at V₁, and 3462 and 3423 at V₂. This gives the table. The computer check uses a distinct implementation from the discovery search. It builds all candidates from incident quadrilaterals, checks their patch boundaries and verifies the two outer cycles coincide, with nine unit steps and total positive turning 360°. Cancelling opposite internal edges leaves a convex polygon traversed once. Winding numbers then give exact coverage by the positively oriented tiles.

The following witness lists a label followed by its successive old and new elevation indices. Write 6 for the origin.

    V₂ 43    V₁ 32    U₂ 62    V₁ 26    U₃ 63
    U₄ 63    V₂ 36    V₂ 65    V₁ 65    U₂ 23

Run `python3 verify.py` and `python3 detour.py` from this folder. A breadth-first search verifies that the component has 87 states and 176 undirected edges, and 10 is the shortest possible length.

## 2. Scaling

Enlarge all lengths by a positive integer m and subdivide every tile into m² elementary tiles of the same shape. Each small triangle and its counterpart have identical projected positions. Three U families and one V family move by m lattice steps, while label V₁ moves by 2m steps. Each family has m² small triangles, hence a total graph-distance lower bound of 6m³.

At the initial endpoint the only small triangles that can border two rhombi are at a macro triangle's corners. At each corner the available shifts agree exactly when the corresponding pair of large rhombi was flippable. Thus there are just three possible first moves. The squared-distance increases are m+1, 1, m+1 respectively for U₂, V₁, V₂. This follows by multiplying the desired displacement by m while keeping each flip unit length.

Each macro flip can be performed by m³ small flips. A macro flip translates a triangle of side m through m layers in a unit direction d. Perform m rounds. In each round translate each of its m² elementary triangles once by d, in decreasing order of their centers projected onto d. For any outward-facing edge with positive normal component along d, the required swept face is available. Along the outer boundary it is in the current leading layer. Internally the neighbor across that edge has already moved and left exactly this face. No elementary side is parallel to d. Thus each unit move uses either one square or the required pair of rhombi. The faces behind the outer boundary accumulate in the trailing layer. This simulates each macro flip in m³ unit flips. The displayed witness therefore yields a path of length 10m³.

## 3. A lower bound that sees detours

Here are elementary accounting rules giving a stronger bound. They are included so the argument can be checked without relying on an optimization program.

In projection, let F be the three adjacent U triangles with labels 2,3,4, a convex trapezoid. Let G be the two adjacent V triangles with labels 1,2, a parallelogram. Write mF and mG for their dilations with the elementary triangular mesh. A flip preserves the label of the moved triangle, and its elevation changes by one edge of the opposite mesh. All projected vertices stay inside these domains. Indeed the two projections of every new vertex already occur separately on the old prism faces. Convexity then keeps every projected edge inside.

For every small triangle f of mF and directed edge e of mG assign an antisymmetric number X(f,e). For every small triangle g of mG and directed edge d of mF assign Y(d,g) in the same way. These are amounts charged when f moves along e or g moves along d. Require

    |X(f,e)| ≤ 1,     |Y(d,g)| ≤ 1,
    ∑ X(f,e) + ∑ Y(d,g) = 0,                                   (1)
    e around g   d around f

where both boundaries are taken counterclockwise. Then the total charge is independent of the flip path and supplies a lower bound on its length.

**Why the charge is invariant.** Take a closed sequence, for instance one path followed by the reverse of another. Let x(f,e) and y(d,g) denote the signed net traversals on the corresponding directed edges, using one reference orientation per edge. Each triangle makes a closed walk. A closed edge walk in a triangulated disk is a unique sum of oriented triangle boundaries, with coefficients the winding numbers. Denote the coefficients of the f walk by z(f,g), and of the g walk by w(f,g). Thus

    x(f,e) = ∑g z(f,g) [g:e],      y(d,g) = ∑f w(f,g) [f:d],

where [g:e] is +1, −1 or 0 according to occurrence with the chosen orientation.

For a pair of mesh edges d and e, count the corresponding quadrilateral with sign equal to the sign of det(d,e). A flip moving f along e changes this signed count by [f:d]. A flip moving g along d changes it by −[g:e]. To see the signs, an edge of the moving triangle traversed counterclockwise consumes its swept quadrilateral if the shift points right, and produces it if the shift points left. Interchanging d and e reverses determinant sign.

The total change is zero. Substitution gives

    ∑f,g (z(f,g)−w(f,g)) [f:d] [g:e] = 0

for all d,e. Taking triangle boundaries is injective on a disk, so applying injectivity in the two meshes successively gives z = w. Substituting this into the total charge gives zero by (1).

## 4. A small table that works at every scale

The following table prescribes charges for U triangles in each indicated large face of F as they travel across one indicated large face of G, or vice versa. Each row concerns a unit reference triangle (O,Hᵢ,Hᵢ₊₁) in the elevation plane. Its three counterclockwise edges are O to Hᵢ, Hᵢ to Hᵢ₊₁ and Hᵢ₊₁ to O. Each pair of numbers gives a tangential value at the start and end of the edge, in the indicated unit direction.

| Moving label | Elevation face | First edge | Second edge | Third edge |
|---|---|---|---|---|
| U₂ | V₁ | 1,0 | 1,1 | 0,−1 |
| U₃ or U₄ | V₁ | 1,−1 | 1,1 | 0,−1 |
| U₂, U₃ or U₄ | V₂ | 1,0 | 1,1 | −1,−1 |
| V₁ | U₂ | −1,0 | −1,−1 | 1,0 |
| V₁ | U₃ | 0,−1 | 1,1 | −1,−1 |
| V₁ | U₄ | 1,1 | −1,0 | −1,−1 |
| V₂ | U₂ | −1,0 | −1,1 | 0,0 |
| V₂ | U₃ | 0,0 | −1,−1 | 1,0 |
| V₂ | U₄ | 0,−1 | 1,1 | −1,−1 |

At each vertex the two incident tangential components specify a unique vector. Interpolate these three vectors affinely across the large elevation triangle, scaled to side m. The charge along a unit directed edge is the dot product at its midpoint with the step vector. Use the row matching its two large faces, regardless of the small triangle's orientation.

Here are the checks.

1. On each shared side the displayed pairs agree after reversing and negating one pair. Thus charges there are unambiguous.
2. All entries have magnitude at most one. At every vertex the two incident entries sum to a number of magnitude at most one. This bounds the component along the third lattice direction as well, because the three counterclockwise unit edge vectors sum to zero. Affine interpolation proves the bound throughout.
3. The sum of the six entries for each pair of faces is the negative of the corresponding sum with their roles exchanged. The circulation around a large face is m/2 times this sum. The circulation around each small face is 1/m² of that around the large one, since the field is affine and the small faces all have equal area. Equivalently, use constant curl and exact midpoint integration. Hence (1) holds.

On the scaled witness path each of the m² triangles of a moving macro face traverses the same m-step straight route. Its charge is m times the average of the two endpoint values. The doubled averages for the ten macro flips in order are

    2, 2, 1, 1, 2, 2, 0, 2, 2, 2.

The total charge is therefore 8m³. This proves the lower bound for every path, including those that temporarily move tiles away from their targets. The checker in `detour.py` verifies the table and the ten macro moves using only integers.
