# Many lengths in a tiling by equilateral triangles

A **t-perfect** tiling has no two tiles that are translates. Equal sizes can therefore occur only in opposite orientations. The board may be any convex member of its shape class. The hexagon need not be regular.

[Richter, Theorems 1 and 2](https://arxiv.org/abs/1903.10431v1) gives the upper bounds and many smaller constructions. Each example below attains its upper bound. The examples can be checked directly, independently of any assertion about infinite families.

| Board | Triangles | Sizes | Diagram | Coordinates |
|---|---:|---:|---|---|
| Hexagon | 20 | 16 | [SVG](examples/hexagon20.svg) | [JSON](examples/hexagon20.json) |
| Triangle | 27 | 22 | [SVG](examples/triangle27.svg) | [JSON](examples/triangle27.json) |
| Trapezoid | 26 | 22 | [SVG](examples/trapezoid26.svg) | [JSON](examples/trapezoid26.json) |
| Parallelogram | 24 | 20 | [SVG](examples/parallelogram24.svg) | [JSON](examples/parallelogram24.json) |

![Twenty equilateral triangles forming a hexagon, with repeated sizes paired by color](examples/hexagon20.svg)

## Check a construction

From this directory run the following commands with Python 3.10 or later.

```sh
python3 verify.py examples/*.json
python3 family.py hexagon 20 | python3 verify.py
python3 family.py triangle 27 | python3 verify.py
```

Use a basis of two unit vectors at 60°. A tile `[x,y,s]` has vertices (x,y), (x+s,y), (x,y+s). The board bounds give closed intervals for x, y and x+y. The verifier checks containment, shape, nonzero lengths, area, number of sizes and uniqueness of signed sizes. It compares oriented edge multiplicities on each supporting line, so winding numbers give exact coverage. At orders through 1,000 it also tests every pair of triangles for separation. The optional ordinary generator allows repeated translates.

## Proposed infinite results

The [main proof](proof.md) gives a recurrence with integer coordinates. The [effective reduction](effective.md) uses a bound on linear forms in logarithms, then rational approximation, to bring the remaining checks down to h ≤ 1,200. Here h is the order of the starting hexagon minus two. The [cubic construction](cubic/proof.md) gives a second route for ordinary hexagons. Combined with Richter's results, the proposed optima include n−4 sizes in ordinary hexagons for every n ≥ 9, and n−5 sizes in t-perfect triangles at n=15 and every n ≥ 17.

These longer arguments need independent mathematical review. The exact scripts test the finite inequalities and cases identified in the proofs. The scripts by themselves do not establish that these cases suffice.

```sh
python3 endpoints.py
python3 small.py
python3 effective.py
(cd cubic && python3 reduce.py && python3 test.py)
```

The generator uses four alternate seeds in `special.json`. Their output is verified geometrically by `small.py`. The ranges supported for each board appear in the [construction table](proof.md#main-result).

## Small exclusions and the remaining entries of Theorem 2

The [finite reduction](exclusions.md) uses plantri and a separate C++ program. Its ten exclusions and two positive controls are optional and run separately from the root suite. Combined with Richter and the proposed infinite constructions, the following gives the outstanding cases for t-perfect tilings. Each order n counts tiles.

| Board | Proposed conclusion |
|---|---|
| Hexagon | Exists at 11 and every n ≥ 14. Maximum n−4 sizes there except 11 sizes at n=16. |
| Trapezoid | For n ≥ 13 the maximum is n−4 except n−5 at 13 and 15. |
| Parallelogram | For n ≥ 13 the maximum is n−4 except n−5 at 13, 14, 16, 17 and 20. |

The t-perfect triangle conclusion above uses the positive constructions alone with Richter's bounds. The pentagon case was already settled by Richter.
