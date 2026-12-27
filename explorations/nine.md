# Nine square sizes give 16 tilings

**Proposed computer-assisted classification.** Tile the plane with squares of sides 1 through 9, using every size. Two squares may never share a complete side of both. For each size, the symmetries of the whole tiling must be able to carry any square of that size to any other. Up to rigid motions and reflection, there are **16** tilings. Every one fits a unit grid, and none has an infinite straight line made of tile boundaries.

The count drops from [40 with eight sizes](survey.md). More available sizes can make the problem harder because the new size must appear, and all of its copies have to be interchangeable by global symmetries.

![All sixteen nine-size tilings with one color per size](six-squares/nine.svg)

[Exact coordinates](six-squares/nine.json) · [How to recognize sliding strips](cylinders.md)

## Exhaustion

The [strip reduction](squares.md#geometry-of-strips) leaves a unit grid unless there is only one direction of fault lines. Orient those lines horizontally. Without a vertical mirror, different strip orbits have disjoint sets of sizes. Restricting the [cylinder search](cylinders.md) to sides at most 9 gives just six possible sets.

| Sizes | Number of strip types |
|---|---:|
| 1, 2, 3, 4 | 1 |
| 1, 2, 3, 4, 6, 7, 8, 9 | 1 |
| 1, 3, 4, 5, 6 | 3 |
| 2, 3, 5, 7, 8, 9 | 5 |
| 2, 3, 5, 7, 9 | 1 |
| 2, 4, 6, 8 | 1 |

These intersect pairwise and none contains all nine sizes. Thus the remaining case has a vertical mirror. It fits a grid after doubling horizontal coordinates.

Use the [same lattice and orbit search](survey.md) with largest side 9. One square of every size contributes 285 units of area. There are at most eight copies of any size modulo translations, or four with only axis-preserving linear parts. So the quotient contains at most 2,280 cells in either search, counting the doubled widths in the second.

For speed, the [enumerator](six-squares/survey.cpp) reduces the nine-size half-turn search by symmetry. For periods (W,0) and (B,H), swapping axes changes the smallest positive vertical step from H to gcd(W,B). Keep the orientation with the larger step, allowing ties. Reflecting horizontally if necessary puts B between 0 and W/2. Both operations preserve the half-turn group. A separate run without these reductions gave the same 16 classes.

| Generated linear group | Integral records before reduction | Integral records after reduction | Doubled records |
|---|---:|---:|---:|
| Half-turn | 104 | 37 | — |
| Two diagonal reflections and their products | 8 | 8 | — |
| All others combined | 0 | 0 | 0 |

[Independent checks](six-squares/verify.py) test coverage on the quotient, prohibited contacts, minimality of the period lattice and transitivity. Canonicalizing over the eight grid symmetries and every choice of largest-square anchor gives 15 classes with point group order two and one with order four. The latter is #16, with period area 1,140.

One extra check rules out faults even in the integral solutions. For each square with lower left corner (x,y) and side s, mark x+1 through x+s−1 modulo gcd(W,B), and y+1 through y+s−1 modulo H. A marked coordinate is crossed by a tile interior somewhere along that line, since the period vectors generate exactly those coordinate steps. Every residue in each direction is marked.

## Reproduce

From the repository root run

```sh
python3 -B explorations/six-squares/nine.py
python3 -B explorations/six-squares/nine.py --search
python3 -B explorations/six-squares/draw.py --nine
```

The first command checks the saved representatives. The second repeats the strip and orbit searches with g++ and C++17 and can take several minutes. The last redraws the sheet.
