# Two independent offsets need a square of side at least 18

**Follow-up.** [Exactly four size sets through side 23 allow two independent offsets](companions.md). The new search excludes additional strip orbits at each of the five possible periods.

**Proposed computer-assisted result.** For fixed positive integer square sizes, the smallest possible largest side in a unilateral equitransitive tiling with **two independently variable offsets** is **18**. This allows any number of different sizes. Moreover, when all sizes are at most 23, two independent offsets require sizes 7, 9 and 18 to occur. Three independent offsets require a largest side of at least 24. We make no claim that 24 suffices.

Here offsets measure horizontal differences between marked vertical tile edges, with common translation removed. Two offsets are independent if they can vary over an open set in the plane. The [earlier parameter bound](dimensions.md) asks how many different sizes are needed. This calculation asks how *large* they must be.

![Eight cylinders with every size used once per period](six-squares/levels.svg)

Each picture is a window into a periodic strip. In #1 and #3 a straight vertical cut can open the cylinder into a rectangle along tile edges. The other six cannot be opened by such a cut. Compare #1 and #2, with exactly the same widths, heights and sizes.

## Why distinct squares matter

As in [the parameter argument](dimensions.md#the-obstruction), let r count the strip orbits with trivial stabilizer after factoring out the horizontal period W. At most r+1 offsets can vary independently. Thus two independent offsets require a strip in which every size present occurs **exactly once** per period. Otherwise a symmetry carrying one copy to another in the same strip would give a nontrivial stabilizer. Three independent offsets require two such strips with disjoint size sets. This argument concerns the families capable of varying over an open set. Exceptional individual members can acquire extra symmetry.

The table exhausts these cylinders with sides at most 23. We identify translations, horizontal reversal and vertical reversal, keeping the periodic direction horizontal. It lists possible strips, without requiring that an arbitrary proposed set of *additional* sizes can accompany a given strip.

| Strip numbers | W × H | Sizes |
|---|---|---|
| 1–2 | 32 × 33 | 1, 4, 7, 8, 9, 10, 14, 15, 18 |
| 3 | 33 × 32 | 1, 4, 7, 8, 9, 10, 14, 15, 18 |
| 4–5 | 35 × 45 | 1, 2, 5, 7, 8, 9, 11, 16, 17, 18, 19 |
| 6–7 | 44 × 51 | 3, 4, 6, 7, 9, 10, 11, 12, 13, 15, 18, 21, 23 |
| 8 | 56 × 52 | 2, 3, 4, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 23 |

All four sets contain 7, 9 and 18. No pair is disjoint. This proves the lower bounds.

**Attainment.** Use any listed strip alone. Generate the plane with the period W and half-turns about (u/2,H) and (v/2,0). The adjacent inverted strips have horizontal phases u and v modulo one relative to the first. For nonintegral u and v, neither seam can align equal sides. Every other seam is a symmetry image of one of these. Each size occurs once in the original strip modulo W, so the resulting action is transitive at each size. Marking edges in the two adjacent strips relative to a fixed original edge recovers u and v up to constants. In particular, the classical [Moroń rectangle](dimensions.md#a-small-network-calculation) in #1 attains the bound of 18.

## Exhaustion by horizontal levels

For every nonempty subset of sides 1 through 23, let m be its largest member and A the sum of squares. The period and strip height are integers by [the strip argument](squares.md#geometry-of-strips). Factor A as WH with W > m and H ≥ m. The strict inequality prevents a square touching its own translate along a full side.

The [first pass](six-squares/levels.cpp) forgets left coordinates. At height zero choose a subset of sides summing to W. A square of side s beginning at height y contributes s to the width ending at level y+s. At the next level below H with positive ending width, start a subset of the unused squares with precisely that total width. This balance is forced by taking horizontal sections immediately below and above the level, even if the newly exposed intervals are disconnected. Skip empty levels. Reject any branch where the largest remaining square cannot fit vertically. Choosing each subset in decreasing order enumerates it once.

Only ten assignments of bottom heights survive, counting vertical reversals. The [second pass](six-squares/levels.py) now restores the horizontal coordinates on the cylinder. Fill the left end of one lowest exposed interval with any unused square of the prescribed bottom height that fits. At a flat level try every start, anchoring the first square at zero by translation. Identify sign changes of both coordinates and translations modulo W. This leaves the eight [coordinate records](six-squares/levels.json) pictured above.

For an independent check on the records, verify unit-cell coverage, distinct sizes, width and height bounds, lack of internal horizontal faults, and canonical form. A vertical cut at integer p is possible just when no square of side s and left coordinate x contains p among x+1 through x+s−1 modulo W.

## Reproduce

```sh
python3 -B explorations/six-squares/levels.py
python3 -B explorations/six-squares/levels.py --search
python3 -B explorations/six-squares/draw_strips.py
```

The middle command compiles the level search with g++ and C++17 and compares its output after horizontal placement with the saved catalog.
