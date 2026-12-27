# A proposed classification for squares of sides 1 through 6

[Survey of all 37 sets, including eight sizes](survey.md) · [Jump to the 34 seven-size tilings](#adding-side-length-7) · [When can strips slide?](sliding.md)

**Computer-assisted result for review.** There are exactly **31** unilateral equitransitive tilings of the plane with these six sizes up to isometry, including reflection. Every one lies on a unit grid after a rigid motion.

![Three repeating square patterns with one color per size](six-squares/sample.svg)

[View the complete atlas](six-squares/atlas.svg). The first step below rules out continuous sliding and leaves a half-unit grid. The second enumerates the discrete possibilities.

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

## Enumerating the tilings

[Compare all 31 patterns](six-squares/atlas.svg) · [Exact representatives](six-squares/tiles.json) · [Search](six-squares/enumerate.cpp) · [Checker](six-squares/verify.py)

Take the full translation lattice Λ. The quotient of the symmetry group by Λ is a subgroup G of the eight linear symmetries of a square. Each size forms a single orbit on the quotient plane, so its multiplicity divides the order of G. We allow every such multiplicity independently, retaining the possible sums of areas for each initial segment of sizes.

Run two searches.

* For an integral grid take horizontal scale q = 1. Up to conjugacy the possibilities for G are the eight rows below.
* For a possibly nonintegral grid, orient the sole fault direction horizontally. The strip argument ensures a vertical mirror. All symmetries preserve the fault direction. Thus G is generated either by a vertical reflection, or by that reflection and a half-turn. Take q = 2 by doubling just x. The least horizontal period in these units is even. We allow both parities for the horizontal component of a slanting period.

Write the lattice basis as (W,0), (B,H) with 0 ≤ B < W, W,H positive. This is unique by taking the least horizontal period and the smallest positive vertical component. Its index WH is q times the area sum. Try all such bases, requiring W > 6q and W divisible by q. Reject a translate of the largest tile overlapping itself or sharing a full side. For each positive height jH ≤ 6 it suffices to check the least absolute residue of jB modulo W. The same test covers smaller self-translates since a forbidden vector for a smaller size would overlap the largest. Each generator must also preserve Λ, checked on both basis vectors.

Translate a lower left corner of a size 6 square to zero. For a symmetry with linear part g let t(g) be the lower left corner of its image, modulo Λ. On size 6 corners the action is x ↦ gx + t(g), so

    t(gh) = t(g) + g t(h)  modulo Λ.

There is only one shift per linear part because Λ is the full translation lattice. Try every residue for each generator, checking its order, the composition rule on the generated group, and compatibility of each size 6 image with the anchor. On size s corners the shift changes by

    (s − 6) (g(q,1) − (q,1)) / 2

as is seen by applying the isometry to the center. This includes glide reflections.

Place one orbit per size in decreasing order. For each size below 6 try every residue and retain only the least representative of each orbit. Against a size t ≥ s square, the difference of lower left corners (smaller minus larger) is forbidden in the open rectangle (−qs, qt) × (−s, t). For equal sizes also forbid (±qs,0) and (0,±s). Reduce all these integer differences modulo Λ. Test within and between orbits, ignoring duplicate images within one orbit. Recurse only when the remaining area is attainable. Disjoint interiors and the area equality give coverage. This enumerates every possible tiling, allowing duplicate descriptions.

| Linear parts | Integral records | Doubled x records |
|---|---:|---:|
| Identity | 0 | — |
| Half-turn group | 104 | — |
| One axial reflection group | 4 | 4 |
| One diagonal reflection group | 0 | — |
| Quarter-turn group | 16 | — |
| Both axial reflections and their products | 32 | 32 |
| Both diagonal reflections and their products | 8 | — |
| Full square group | 0 | — |

All 36 records in the second run have even horizontal coordinates and even B, and all reduce to cases in the first run. In particular a unit grid suffices. The 164 records in the first run give **31 congruence classes**. Nineteen have point group order two and twelve have order four.

## Checking the answer

Each JSON entry consists of [W,B,H] and a list of [side,x,y] triples. Repeat by the two lattice vectors above. The atlas shows 28 by 28 windows, with tiles trimmed at the frame. The period area is WH. The entry number is its position in the file, starting at one.

From this directory run the following commands.

```sh
python3 strip.py
python3 six-squares/verify.py
python3 six-squares/verify.py --search
python3 -B six-squares/draw.py
```

The second command independently checks the lower bound. It counts covered unit cells on each quotient, checks contacts across seams, and tries all eight linear maps with all shifts taking one chosen square to another of its size. This checks transitivity and rules out extra translations. To compare two tilings, transform each by every grid symmetry, restore the unique lattice basis, anchor each possible largest square, sort the tiles and take the least description. Any congruence must occur among these choices because square edges determine the axes. The third command compiles the C++17 search with g++, rechecks its output and compares the resulting set to the saved list. The last command redraws both figures from the list.

## Adding side length 7

**Proposed extension.** Requiring all seven sizes 1 through 7 gives **34 congruence classes**, again all on a unit grid.

![Three examples with seven sizes](six-squares/seven-sample.svg)

[All 34 patterns](six-squares/seven.svg) · [Coordinates](six-squares/seven.json) · [General sliding criterion](sliding.md)

The seven-size strip search has exactly the same two surviving sets with the same counts as before. Neither contains 7. This excludes the case of a single fault direction without a perpendicular mirror. The half-grid reduction follows as before.

In the lattice enumeration replace the largest side 6 by 7 throughout, including in the corner shift formula and the self-contact test. The area sum for one of each size is 140. There are at most 1,120 grid cells per period in either search because the doubled search uses groups of order at most four.

| Linear parts | Integral records | Doubled x records |
|---|---:|---:|
| Half-turn group | 156 | — |
| Quarter-turn group | 46 | — |
| Both diagonal reflections and their products | 4 | — |
| One axial reflection group | 0 | 0 |
| Both axial reflections and their products | 0 | 0 |
| All other groups combined | 0 | — |

Of the 206 records, 34 survive identification up to congruence. Twenty-two have point group order two and twelve have order four. No doubled-grid records appear, so in fact no seven-size tiling in the list can have just one fault direction. From the explorations directory run

```sh
python3 strip.py --seven
python3 six-squares/verify.py --seven
python3 six-squares/verify.py --seven --search
python3 -B six-squares/draw.py
python3 -B six-squares/draw.py --seven
```

The strip search can take several minutes. For the general question of when to expect a continuous family at fixed lengths, see the separate [sliding argument](sliding.md).
