# Six square sizes force a discrete set of tilings

**Proposed result.** For side lengths exactly 1, 2, 3, 4, 5, 6, every unilateral equitransitive plane tiling lies on a half-integer grid after rigid motion. There are only finitely many up to congruence. In particular there is no continuous sliding family. This leaves the finite classification open.

We use the definitions of [Wang and Sun, §2](https://arxiv.org/abs/2612.08705v1). No two squares share a complete side of both, and global isometries of the tiling act transitively on the squares of each fixed size.

## Geometry of strips

The tiling is locally finite. All axes agree by propagation across positive-length contacts along generic paths. The translation subgroup is discrete and has index at most eight in the symmetry group, since there are only eight linear parts. Centers are a finite union of translation orbits by equitransitivity. They cover the plane within bounded distance, so translations have rank two.

Call a full line contained in the union of boundaries a fault line. For a generic horizontal section, all vertical edges it meets have the same x coordinate modulo one, since the square widths are integers. Two sections through a common square have the same phase. Thus the phase is locally constant in height wherever some tile crosses the given height, and constant throughout an interval without a horizontal fault line. Equivalently, use the open vertical projections of tile interiors, whose union omits exactly the fault heights. Intersecting projections give the same phase. Exchange x and y for the other assertion. With no faults the grid is integral. With faults in both directions each transverse fault fixes the phase on every section, again giving an integral grid.

It remains to consider horizontal faults only. They form a discrete periodic set with successive distances positive integers, by a generic vertical section. The group has a least positive horizontal translation W, since the two independent translations have integral vertical components. W is integral by the section argument. Consecutive fault lines delimit minimal strips. Each has integral height H and one horizontal phase. A global symmetry of the form (x,y) ↦ (c−x,y) would fix every strip. Every phase p would satisfy 2p = c modulo one, giving the asserted half-grid.

## Testing the absence of such a mirror

Assume there is no such symmetry. The stabilizer of one strip modulo horizontal translations injects into the four sign choices on the axes. It cannot contain the sign pair (−,+), so its order is at most two. Any symmetry taking a square to another in the same strip preserves that strip. Thus in a width W period there are at most two squares of each size. Distinct strip orbits have disjoint size sets, since a common size would give a symmetry taking one strip to the other.

Normalize a strip to height interval [0,H] and phase zero. If any size occurs twice, a single nonidentity element must interchange every doubled size and preserve each singleton modulo W. It acts by

    (x,y) ↦ (r−x,H−y)   or   (x,y) ↦ (x+r,H−y).

Here r is integral, and for the second choice 2r is divisible by W. This includes glides. If m is the largest size present, H ≥ m and W > m. A smaller period overlaps a square with its translate, and equality shares a whole side.

Run `python3 strip.py`. It tries all nonempty multiplicity vectors in {0,1,2}⁶, all such W,H with WH equal to the strip area per period, and all integral fillings on the cylinder. The skyline records occupied column heights. At a lowest run preceded by a higher column the next square covering the first cell must begin there and rest entirely on that level. At a flat level one may start at any x, fixing x = 0 only for the first square by translating the whole strip. Each insertion tests full contacts left, right and below, including periodic wrapping. The final symmetry test uses lower left corners, subtracting the side length in reversed coordinates.

| Surviving size set | Symmetry | Rooted records |
|---|---|---:|
| 1, 2, 3, 4 | Half-turn | 4 |
| 1, 3, 4, 5, 6 | Half-turn | 14 |

The search can overcount, for example by allowing a further fault in the strip. Even these candidate sets cannot partition the six sizes. Both are needed to cover 2 and 6, yet they overlap. This proves the half-grid assertion.

Finally each size occurs at most eight times modulo the translations, so their fundamental area is at most 8(1²+⋯+6²) = 728. After doubling coordinates this gives a sublattice of the integer grid of index at most 2,912. There are finitely many such sublattices by Hermite normal form and finitely many square placements modulo each. This proves finiteness.
