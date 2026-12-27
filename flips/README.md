# A board with exactly two tilings and no flip

**Extension.** The [layer count](layers.md) gives exactly any prescribed number of isolated tilings on a single twelve-sided board.

**Proposed counterexample.** [Fernique and Sizova, Section 4](https://arxiv.org/abs/2406.16402v1) ask whether any two tilings on the same simply connected region can be joined by their flips, explicitly allowing thin rhombi in the two endpoints. This version fails even for a disk with twelve unit sides. There is no possible first move in either state, so it also refutes Conjecture 1 independently of how “towards” is interpreted.

All tilings below are edge-to-edge on the fixed board, with no identification by board symmetries. A thin rhombus has side 1 and angles 30° and 150°. A flip exchanges a triangle and an incident square for a translated triangle and two such rhombi, or vice versa.

![Two isolated states on the same board. The letters name projected triangle positions.](frozen.svg)

See also [a connected example](detours.md). Three moves are available but every one increases the moving triangle’s distance from its target.

## 1. The construction

Use indices modulo 6. Let Uᵢ and Vᵢ be unit vectors at angles 60i and 60i+30 degrees respectively, and let O be the origin. Define

    Zᵢ = Uᵢ + Vᵢ,       Wᵢ = Uᵢ + Vᵢ₊₁.

The boundary visits Zᵢ, Wᵢ alternately in increasing index order. These are points at angles 60i+15° and 60i+45°, with radii 2 cos 15° and √2. The cycle is simple because consecutive vertices lie on successive rays 30° apart. Its angles alternate between 90° and 210°.

Write Tᵢ for the triangle (O,Uᵢ,Uᵢ₊₁) and Dᵢ for (O,Vᵢ,Vᵢ₊₁). A sum of segments below denotes the parallelogram obtained by adding all pairs of points. For each i take the following three tiles.

| First tiling | Second tiling |
|---|---|
| Tᵢ | Dᵢ |
| [Uᵢ,Uᵢ₊₁] + [O,Vᵢ₊₁] | [O,Uᵢ] + [Vᵢ,Vᵢ₊₁] |
| Uᵢ + Dᵢ | Vᵢ₊₁ + Tᵢ |

For the first tiling, the Tᵢ make a central regular hexagon. The six rhombi attach to its edges and have outer edges Wᵢ Zᵢ₊₁. The triangles Uᵢ + Dᵢ close the intervening gaps along Zᵢ Wᵢ. In the second tiling the central hexagon is rotated 30°. Its rhombi have outer edges Zᵢ Wᵢ and the translated Tᵢ have outer edges Wᵢ Zᵢ₊₁. In either construction the positively oriented tile boundaries cancel on every internal edge, leaving exactly the prescribed simple cycle traversed once. Winding numbers therefore give coverage with multiplicity one.

## 2. Why no flip is possible

For a rhombus define its sign by the directed angle from its U side line to its V side line, modulo 180°. The two possibilities are +30° and −30°. Every rhombus in either tiling has sign −30°. Indeed, in the first tiling the generating directions are Uᵢ₊₂ and Vᵢ₊₁. In the second they are Uᵢ and Vᵢ₊₂.

A forward flip needs a square. There is none. A reverse flip needs two thin rhombi of opposite signs, since their triangle edges have different directions while the sweeping translation is common. There is no such pair. This proves disconnection without any search.

## 3. More than two isolated states

For any r ≥ 1 place r copies of the board in a chain at translations

    j(Z₀ + W₀),      j = 0, …, r−1.

Successive copies share just one whole side. In the first board the only vertices with horizontal coordinate at least 1 and positive vertical coordinate are Z₀ and W₀. The other two vertices with horizontal coordinate at least 1 lie below the axis. In the overlap range of horizontal coordinates, from 1 to 1+√3/2, the upper edge of the first board is W₀ Z₀, and the lower edge of the next board is that very same segment by central symmetry. Nonconsecutive copies are disjoint. The union is a polygonal disk.

Choose either tiling independently in each copy. There are at least 2ʳ tilings of this board, all isolated, since there are still no squares and all rhombi have the same sign.

![Three copies joined edge to edge and an example after straightening their rhombi](rooms.svg)

Even identifying states related by a board symmetry cannot restore connectivity on all the chains. Their symmetry group has at most 2(10r+2) elements, since an isometry is determined by the image of one directed unit boundary edge. Thus for r = 8, even this coarse bound leaves multiple inequivalent isolated tilings.

## 4. Why there are exactly 2ʳ

Rotate every directed V edge of the boundary by −60°, leaving all U edge vectors unchanged. The same operation on the entire tiling is well defined on vertices. The steps of each color sum separately to zero around each tile, and the board is a disk. Equivalently use the two components P,Q of the lift and send x to P(x)+R Q(x), where R is rotation by −60°.

The boundary of each copy becomes a regular dodecagon with vertices Uᵢ+Vᵢ₋₁ and Uᵢ+Vᵢ. The translation between copies becomes (2+√3,0). Adjacent dodecagons share a vertical side. This transformed boundary is determined solely by the board, since its sides are subdivided into unit steps starting at the corners.

Take any tiling of the original chain. All its edge directions are multiples of 30° because this holds on the boundary and propagates across the connected tile adjacency graph. By area it has 12r triangles, s squares and h thin rhombi with 2s+h = 6r. Under the operation, triangles preserve orientation and area. Each quadrilateral contributes signed area at most 1, and a square contributes only 1/2. Only a rhombus of sign −30° contributes 1. Signed areas add to the signed area enclosed by the transformed boundary because internal edges cancel.

That area is 3√3 r + 6r, as is seen by transforming one of the displayed tilings. Equality forces s = 0 and all 6r rhombi to have sign −30°. Every transformed tile now has positive orientation, so the simple transformed boundary gives a genuine tiling by squares and triangles. The transformation is injective, with inverse obtained by rotating the V steps back.

It remains to bound the number of pure tilings of the regular chain. Now project away all V steps by summing only the U steps. Each regular dodecagon projects to the unit regular U hexagon, and the centers are separated by 2U₀. The hexagons meet only at vertices. By winding number every projected elementary U triangle inside these hexagons occurs exactly once. The other tiles project to points or line segments.

Follow parallel opposite U edges through any succession of squares. They all project to one and the same U edge. The two ends of such a strip are therefore determined. An outer projected edge belongs to exactly one triangle and one boundary edge, while a radial projected edge belongs to exactly two triangles. All six outer U edges of each room remain on the boundary since joints are V edges. In each regular dodecagon the six projected triangles Tᵢ are thus joined by straight strips of dᵢ squares to the outer U edges [Uᵢ,Uᵢ₊₁]+Vᵢ. Consecutive Tᵢ are joined to each other by the radial-edge strips. We allow a strip to have zero squares. Work relative to that dodecagon’s center.

The elevation of Tᵢ is aᵢVᵢ, where aᵢ = 1−dᵢ. The strip connecting Tᵢ to Tᵢ₊₁ requires

    aᵢ₊₁ Vᵢ₊₁ − aᵢ Vᵢ = bᵢ (Vᵢ₊₁ − Vᵢ),      bᵢ ≥ 0.

Here bᵢ is the number of squares in this strip. Since Vᵢ and Vᵢ₊₁ are linearly independent, aᵢ = aᵢ₊₁ = bᵢ. The common integer is between 0 and 1. Hence the U families have at most two choices per room. The same strips determine every square, since no projected U edge has two terminal boundary occurrences. The remainder is uniquely filled by V triangles, propagating from any exposed side. This gives an upper bound of 2ʳ tilings and completes the proof.

The test `python3 frozen.py` checks the boundaries, all first moves, the one-room rotation and all combinations for one through five rooms. The unbounded result uses the argument above.
