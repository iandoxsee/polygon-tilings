# Exactly four integer size sets through 23 allow two independent offsets

**Proposed computer-assisted classification.** Consider unilateral equitransitive tilings by squares with fixed positive integer sides at most 23. Every specified size must occur. Two squares may never share a whole side of both, and the symmetries of the tiling must be transitive on each size. The sets permitting two independently variable offsets, in the sense of the [parameter bound](dimensions.md), are exactly the following.

| Sides | Strip numbers |
|---|---|
| 1, 4, 7, 8, 9, 10, 14, 15, 18 | 1–3 |
| 1, 2, 5, 7, 8, 9, 11, 16, 17, 18, 19 | 4–5 |
| 3, 4, 6, 7, 9, 10, 11, 12, 13, 15, 18, 21, 23 | 6–7 |
| 2, 3, 4, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 23 | 8 |

![The eight possible strips with one square of each size in a period](six-squares/levels.svg)

The subtle point is whether a strip in the picture could alternate with a **different** strip using more sizes. The second strip could use repeated sizes, so just comparing the four sets does not settle this. The key restriction is that both strips share one horizontal period.

## Necessity

Use the [parameter argument](dimensions.md#the-obstruction). Outside families contributing at most a countable union of lines and points to the plane of marked offsets, we may assume horizontal faults only, no vertical mirror, and some strip orbit with trivial stabilizer modulo the least horizontal period W. Within such a strip each size occurs once per W. By [the distinct-square catalog](offsets.md), the strip must be one of the eight above. Its W is 32, 33, 35, 44 or 56. The period is the same for all strips in the tiling, even when their intrinsic periods differ.

Suppose there is a further orbit. It uses a disjoint subset of the remaining sizes. Its stabilizer modulo W must be nontrivial, since otherwise two disjoint sets from the table would be required and they all contain 7. The stabilizer acts faithfully on the height axis and hence consists of the identity and one height reversal, as in the [strip analysis](cylinders.md). Consequently each size in this further strip occurs once or twice per W. A singleton must be centered at mid-height and a pair must be exchanged. These conditions apply both to half-turns and to glide reflections. We can forget the horizontal action entirely.

## Searching for a second orbit

For each W use the complement of the corresponding size set in 1 through 23. Try multiplicities 0, 1 and 2. The total area must equal WH for an integer H at least the largest side used. As in the earlier search, singleton sides must have the parity of H. At the bottom count at most one member of each pair and no singletons, except for squares spanning H where every copy counts. This maximum available width must reach W.

Fill the cylinder from the bottom, with the first square at x = 0 by translation. All coordinates may be taken integral by the [strip reduction](squares.md#geometry-of-strips). At each step choose a lowest exposed interval, starting at its left end. A new completely level skyline before finishing would give a fault inside a minimal strip. For a side s starting at height y enforce the following.

* A singleton satisfies 2y+s = H.
* The earlier copy of a pair has 2y+s ≤ H. If the later copy starts at z, require y+z+s = H.
* Disallow full common sides of equal squares, including across the periodic cut.

Every possible further orbit passes these necessary tests. The [search](six-squares/companions.js) finds no completion.

| W | Multiplicity lists after filters | Recursive calls | Completions |
|---:|---:|---:|---:|
| 32 | 14,306 | 1,386,914 | 0 |
| 33 | 11,473 | 1,512,238 | 0 |
| 35 | 2,160 | 169,770 | 0 |
| 44 | 214 | 46,860 | 0 |
| 56 | 2 | 247 | 0 |

Thus any size set allowing an open set of two offsets must itself occur in the table. Each listed set works by the [two half-turn construction](offsets.md).

## Which offsets work in the construction?

Place the saved strip in 0 ≤ y ≤ H. Choose u,v modulo W. Generate copies by half-turns about (u/2,H) and (v/2,0), and translate by W. A top square starting at x with side s meets its inverted copy along a whole side precisely when u = 2x+s modulo W. Each size occurs once per period, so no other equal square can align with it there. Use v at the bottom. Every seam is a symmetry image of one of these two seams.

The table gives **all forbidden residues** for this construction, in the coordinate convention of [the saved strips](six-squares/levels.json). Each remaining pair works. For example, strip 1 permits u = 8 and v = 28, while exchanging those values violates both seams.

| Strip | W | Forbidden u at top | Forbidden v at bottom |
|---|---:|---|---|
| 1 | 32 | 28 | 8, 23, 31 |
| 2 | 32 | 14 | 3, 11, 26 |
| 3 | 33 | 32 | 3, 12, 26 |
| 4 | 35 | 31 | 17 |
| 5 | 35 | 5 | 17 |
| 6 | 44 | 41 | 3, 18, 29 |
| 7 | 44 | 41 | 3, 21, 32 |
| 8 | 56 | 8, 23, 41 | 17, 37, 54 |

For parameters with at least one noninteger value, these constructions are distinct up to isometry within the displayed normalization. A vertical fault would require all strip phases to agree modulo one. So an isometry must preserve the horizontal fault direction. By transitivity on strips we can align the original strips. The catalog distinguishes their classes, and the checker verifies that the only intrinsic symmetry of each original strip preserving the horizontal direction is the identity modulo W. The neighboring copies then determine u and v uniquely. This does not classify every individual tiling with these size sets.

## Replay

Run `node explorations/six-squares/companions.js` from the repository root. For the prerequisite catalog use the [separate replay](offsets.md#reproduce). The checker for the additional orbit uses only small integers and no packages. The reduction from geometry remains a mathematical argument for review.
