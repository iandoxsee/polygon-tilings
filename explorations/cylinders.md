# Which sizes let square tilings slide?

**Proposed classification through side 11.** Of the 2,047 nonempty subsets of {1,…,11}, exactly **13** give infinitely many unilateral equitransitive tilings of the plane up to isometry. The table gives all 13. The other sets admit at most finitely many tilings, possibly none.

Require every chosen size, forbid any pair sharing a complete side of both squares, and require symmetries to act transitively at each size. Picture a stack of horizontal strips. Rotating one strip by a half-turn around a point on its upper edge gives its neighbor. Moving that point slides the neighbor while keeping the strip intact.

![The 21 strips that can slide, grouped by side lengths](six-squares/cylinders.svg)

Each picture shows a window into a horizontally repeating strip. The caption gives the symmetry **within** the strip. Even when this is a glide reflection, we use a half-turn **between** strips.

| Sides | Search records | Strip numbers |
|---|---:|---|
| 1, 2, 3, 4 | 4 | 1 |
| 1, 2, 3, 4, 5, 9, 10 | 8 | 2–3 |
| 1, 2, 3, 4, 6, 7, 8, 9 | 8 | 4 |
| 1, 2, 3, 4, 7, 11 | 8 | 5–6 |
| 1, 2, 5, 7, 9, 10 | 6 | 7 |
| 1, 3, 4, 5, 6 | 14 | 8–10 |
| 1, 3, 4, 5, 6, 11 | 8 | 11 |
| 1, 4, 5, 6, 7, 8, 11 | 6 | 12 |
| 1, 5, 6, 7, 8, 11 | 6 | 13 |
| 2, 3, 5, 7, 8, 9 | 24 | 14–18 |
| 2, 3, 5, 7, 9 | 4 | 19 |
| 2, 4, 6, 8 | 4 | 20 |
| 3, 4, 5, 8, 9, 11 | 6 | 21 |

The result concerns the full list through 11. Individual sliding examples such as sizes 1, 2, 3, 4 are [already known](sliding.md). For the separate problem of two independent offsets, see [the threshold at 18](offsets.md).

## Why these strips exhaust the possibilities

Fix the lengths. Only finitely many tilings can fit a grid of mesh 1/2, by the [period area bound](sliding.md#why-only-one-direction-matters). We classify all tilings that cannot fit that grid, even after a rigid motion.

By the [strip argument](squares.md#geometry-of-strips), these have just one fault direction. A fault is a full line of tile boundaries. Orient the faults horizontally. There is no vertical mirror. A strip between consecutive faults has integral height H and after a horizontal shift its tile corners are integral. Identify points separated by the least positive horizontal period W of the full tiling. On this cylinder each size occurs once or twice in a strip. If any size occurs twice, a single height-reversing symmetry A swaps every pair and preserves the singletons. Distinct strip orbits have disjoint size sets.

The [search](six-squares/strips.cpp) uses the [same test as for eight sizes](survey.md#why-the-finite-search-suffices). Try multiplicities 0, 1, 2 for each size, then every factorization of total area as WH with W strictly greater than the largest size and H at least that size. Equality of W with a side would give a forbidden contact between translates. Fill the lowest exposed interval from its left endpoint. At a completely flat level try every start modulo W, except that the first square can start at zero. Check for forbidden contacts, including across the cylinder cut, and require a common A when there is any pair.

Three small shortcuts in that last case follow from reversing height.

* Every singleton of side s has bottom height (H−s)/2, so s has the parity of H. Only a singleton spanning H can touch the bottom.
* At most one member of a pair can touch the bottom unless its side is H. The sum of the resulting upper bounds on bottom widths must reach W.
* The earlier member of a pair has its center at or below mid-height, since placement proceeds in order of nondecreasing bottom height.

The search returns 106 records. Identifying horizontal translations and the two independent coordinate reversals gives [21 strips](six-squares/cylinders.json). A [second checker](six-squares/cylinders.py) verifies unit-cell coverage, contacts, no internal horizontal fault and exactly two symmetries modulo W for each strip. The nonidentity symmetry A reverses height and is transitive together with the identity on each size. There are 17 half-turns and four glide reflections. The 13 size sets intersect pairwise, so only one strip orbit can occur.

## Exact parameter, including uniqueness

Normalize a first strip to the saved representative in 0 ≤ y ≤ H. A symmetry carrying it to its upper neighbor exists by the single orbit. Compose with A if necessary to reverse height. On the cylinder the resulting symmetry B has vertical action y ↦ 2H−y. If its horizontal action were x ↦ x+t, its square would force 2t to be a multiple of W. Then all strips would have half-integral coordinates, since A has integral offset and A and B reach every strip. Thus

**B(x,y) = (t−x, 2H−y)** with **0 ≤ t < W and 2t nonintegral**.

Conversely, every such t works. Apply A and B on the cylinder and lift by the period W. Both are involutions there. Their height actions generate the reflections in H/2 and H. Alternating products of even positive length give nonzero vertical translations, and odd products reverse height. Thus no extra relation can change a strip in place. The first strip's stabilizer consists of the identity and A. This builds one copy on every height interval of length H with endpoints at multiples of H. The action is transitive at each size. All seams are equivalent to the upper edge of the first strip. Across that seam the two phases differ by t modulo one, so equal sides cannot coincide. The same phase difference excludes a half-unit grid.

Finally an isometry between two resulting tilings preserves the unique fault direction. Compose with target symmetries to align the initial strips. Their normalized records must coincide, since congruence of the strips is exactly what the normalization tests. The remaining strip action is the identity or A modulo W. Compose again to make it the identity. The two values of B now differ by a horizontal translation preserving the strip, hence by a multiple of W. This gives one representative per isometry class in the stated parameter range. The argument does not classify the exceptional half-grid placements.

## Reproduce

```sh
python3 -B explorations/six-squares/cylinders.py
python3 -B explorations/six-squares/cylinders.py --search
python3 -B explorations/six-squares/draw_strips.py
```

The search uses g++ and C++17. Both strip files encode each strip as [W,H,tiles], with triples [size,x,y] for lower left corners modulo W.
