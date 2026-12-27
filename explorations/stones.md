# A tree criterion for triangular stone tilings

For [Propp's Problem 20](https://arxiv.org/abs/2206.06472), write T(n) for the number of tilings of n triangular rows by stones of either orientation. Use triangular lattice coordinates (x,y) with x,y ≥ 0 and x+y < n, adjacent when the difference is ±(1,0), ±(0,1) or ±(1,−1). A stone is an elementary triangular face, covering one vertex of each color x−y modulo 3.

**Proposed criterion.** Fix any two colors B,C. A tiling is determined by its matching of B to C. More precisely, suppose the three colors have equal populations, as a tiling requires. For any perfect matching between adjacent B and C vertices, draw an edge joining the two potential third vertices of each matched pair. These lie on the remaining color A. Identify all outside A vertices with one root. The matching extends to a tiling exactly when this multigraph on the board's A vertices and the root is a tree. Loops and parallel edges count as cycles.

## Proof

Orient each edge from the third vertex actually used toward the alternative. A tiling gives outdegree one at each board vertex and zero at the root. A cycle would have to avoid the root and be directed, since its edges require distinct tails. Inside the board the edges are ordinary nearest-neighbor edges in the coarser triangular lattice of color A. Thus a cycle contains a simple polygon of length L with I strictly interior A vertices. The board is convex, so all these vertices belong to the board.

The polygon contains 2I+L−2 elementary faces of the coarse lattice by Euler's formula. Their centers are precisely the interior B and C vertices. Each boundary edge crosses its own matched pair, whose endpoints are centers of the adjacent coarse faces. This consumes L distinct interior centers. Every boundary A vertex already uses its outgoing cycle edge. The I interior A vertices require 2I further centers inside the polygon, since each of their incident faces lies inside. Only 2I−2 remain. This contradiction excludes cycles.

There are as many edges as board vertices of color A, so acyclicity implies a tree. Conversely orienting a tree toward the root chooses a unique inside third vertex for each pair and uses every inside A vertex once. This gives the required tiling.

## A reduction modulo four

Use B = color 0 and C = color 1. In a tiling with n ≥ 3, the apex takes the first two rows. The center (1,1) of row three must pair with one endpoint of that row. If it used both middle vertices of row four instead, neither endpoint could be covered. Reflection exchanges left and right, so T(n)/2 is exactly the number of trees obtained from matchings containing the pair (1,1) to (0,2). Each such pair forces the left orientation since the alternate third vertex lies in row two.

Consequently T(n) modulo four is twice the parity of this restricted tree count. Equivalently, for each restricted matching form the incidence matrix of its graph over the two-element field with the root row deleted. The matrix is square. Its determinant is one for a tree by leaf elimination and zero otherwise by cycle dependence. Summing these determinants modulo two gives T(n)/2 modulo two.

Run `python3 stone_tree.py`. It rejects cycles during matching enumeration, checks the reflection identity and recovers all [A334875](https://oeis.org/A334875) values through n = 14. The nonzero counts for n ≥ 3 in that range are 2, 8, 12, 72 at n = 9, 11, 12, 14 respectively. This reduction does not establish eventual divisibility by four or higher powers of two.
