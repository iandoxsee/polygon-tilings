# Exactly any prescribed number of isolated tilings

Use the edge-to-edge convention and the [flip rule](README.md) of [Fernique and Sizova, §4](https://arxiv.org/abs/2406.16402v1), allowing unit thin rhombi in the endpoints. Count tilings on a fixed board.

**Proposed theorem.** For any positive integers $p,q$ the twelve-sided disk below has exactly $\binom{p+q}{p}$ tilings. Every tiling is isolated. In particular $p=1,q=t-1$ realizes **every integer $t\ge2$**. Scaling the original twelve-sided example by $m$ gives exactly $\binom{2m}{m}$ states.

![Six isolated tilings at p=q=2, labelled by their layer words](layers.svg)

## 1. Two boards

Use indices modulo six. The vectors $U_i,V_i$ point at angles $60i$ and $60i+30$ degrees and have length one. The frozen board $F(p,q)$ visits these alternating vertices in increasing index order.

$$
Z_i=pU_i+qV_i,\qquad W_i=pU_i+qV_{i+1}.
$$

For $i=0$ the argument of $Z_0$ lies between 0 and 30 degrees, and that of $W_0$ between 0 and 90. The cross products of consecutive position vectors are $(\sqrt3 q^2+pq)/2$ and $(\sqrt3 p^2+pq)/2$ respectively. The rays are therefore strictly ordered around the origin and the boundary is simple.

Rotating only the V steps clockwise by 60 degrees gives the convex board $D(p,q)$ with vertices

$$
pU_i+qV_{i-1},\qquad pU_i+qV_i.
$$

This is the Minkowski sum of the two centered regular hexagons with respective vertices $pU_i$ and $qV_i$. Its sides in U directions have length $p$, those in V directions length $q$, and all angles are 150 degrees. For $p=q$ it is regular. If one parameter vanishes, $D$ is a single regular hexagon.

## 2. Peeling the convex board

Count pure tilings of $D$ using just squares and triangles. At a straight boundary junction the two incident boundary tiles cannot be one square and one triangle. They would leave 30 degrees. Thus every side has a uniform type. At a corner, 150 degrees forces exactly one square and one triangle. Consequently either all U sides have triangles and all V sides squares, or the reverse.

Suppose the U sides have triangles. Every V side carries a strip one square deep. Along a U side the $p$ triangles force $p-1$ inverted triangles in the intervening 60-degree gaps. These twelve strips form exactly the difference between $D(p,q)$ and $D(p-1,q)$.

To verify that geometry, the U side from $pU_i+qV_i$ to $pU_{i+1}+qV_i$ loses one row of the triangular grid. Its new endpoints subtract $U_i$ and $U_{i+1}$ respectively. The V side preceding it is perpendicular to $U_i$ and moves inward by $U_i$. These are precisely the other edges of the forced strips. At $p=1$ each triangle strip ends at one point. This description also proves that any tiling of the smaller board extends uniquely with this choice of outside layer. Interchanging the families peels off a V layer instead.

A regular lattice hexagon $D(p,0)$ has only its ordinary triangular mesh. Area excludes squares by irrationality, and along each edge a triangle on the prescribed side is unique. The same holds for $D(0,q)$. Thus the number satisfies Pascal's recurrence with boundary values one. The tilings correspond to words with $p$ letters U and $q$ letters V, read from outside inward. When one letter runs out, the rest of the word is forced.

Each U layer contributes $6(2p-1)$ triangles and $6q$ squares at its current parameters. The V rule is symmetric. Induction gives $6(p^2+q^2)$ triangles and $6pq$ squares in total.

## 3. Why rotating the steps gives a bijection

An edge direction propagates across adjacent tiles in multiples of 30 degrees. Separate the U and V steps on a path from a fixed boundary vertex. The two sums are independent of the path because each sums to zero around each tile and the board is a disk. This defines the vertex map for either rotation. Choose the initial vertex image as in Section 1. Interior edges cancel from the oriented boundary sum.

Rotating V steps counterclockwise by 60 degrees in a pure tiling of $D$ preserves orientation of every face. Squares become thin rhombi of sign −30 degrees, measured from the U line to the V line modulo 180 degrees. The transformed boundary is the simple cycle of $F$. At every point off the edges, adding the tile winding numbers gives multiplicity one inside and zero outside. Hence the tiles cover with disjoint interiors. Each interior edge already has its two incident faces, so no extra vertex can terminate in its interior. The resulting tiling is edge-to-edge.

Conversely, take any tiling of $F$ with $s$ squares and $h$ thin rhombi. Comparing its area with a transformed pure example separates rational and irrational parts. The triangle count is the same and $2s+h=6pq$. Rotate the V steps clockwise. The resulting signed quadrilateral areas are

| Original type | Signed area after rotation |
|---|---:|
| Square | $1/2$ |
| Thin rhombus of sign −30 degrees | $1$ |
| Thin rhombus of sign +30 degrees | $-1/2$ |

The total signed area is fixed by the boundary of $D$. After subtracting the unchanged triangles, the quadrilaterals must contribute $6pq$. Their sum is at most $s/2+h\le 6pq$, with equality only for $s=0$ and exclusively negative rhombi. All faces now have positive orientation. The same winding argument gives a pure tiling of $D$. The two rotations undo one another.

A forward flip requires a square. A reverse flip requires two opposite signs since one common translation sweeps two different triangle directions. Neither is present. This proves the claim.

For unequal parameters these counts survive even after quotienting by board symmetries. A reflection would interchange the two incident side lengths at some convex corner when mapping it to another convex corner. Their cyclic order is the same at all six, so this is impossible. Every rotational symmetry is a multiple of 60 degrees, and each layer word is already invariant under all six such rotations. In particular the construction with $p=1$ gives every count $t\ge3$ even up to isometry.

## 4. Direct finite check

Run `python3 layers.py` here. One routine builds each word, rotates the steps and checks boundary equality and the full list of moves. A second routine counts pure tilings on $D$ by taking an exposed edge and trying an individual triangle or square. It tracks free 30-degree sectors and cancels oriented edges. It uses no layer restriction.

| $(p,q)$ | $(1,1)$ | $(1,2)$ | $(2,2)$ | $(2,3)$ | $(3,3)$ | $(3,4)$ | $(4,4)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Both counts | 2 | 3 | 6 | 10 | 20 | 35 | 70 |
