# Finite exclusions for small extremal tilings

This argument uses the angle framework of [Richter, arXiv:1903.10431](https://arxiv.org/abs/1903.10431), and the Eulerian triangulations behind Drápal and Hämäläinen, *An enumeration of equilateral triangle dissections* (Discrete Applied Mathematics 158, 2010, 1479–1495). The code should be independently reviewed before treating the zero-survivor computations as conclusive.

## Results

Here a parallelogram and a trapezoid are distinguished by whether they have two or just one pair of parallel sides. Every board is convex and all tiles are equilateral. A t-perfect tiling has no two translated copies.

| Board | Orders | Exclusion | Consequence using Richter's lower bounds |
|---|---|---|---|
| Hexagon | 12, 13 | no t-perfect tiling | the two missing orders in Theorem 2(e) do not occur |
| Hexagon | 16 | no t-perfect tiling with ≥12 sizes | maximum 11 |
| Trapezoid | 13, 15 | no t-perfect tiling with ≥n−4 sizes | maximum n−5 |
| Parallelogram | 13, 14, 16, 17, 20 | no t-perfect tiling with ≥n−4 sizes | maximum n−5 |

## The maps to enumerate

Write m for board sides, n for tile count, b for extra boundary vertices and f for the number of interior six-way vertices. Other interior vertices have three 60° angles and one straight angle. All edges use the same three undirected directions by propagation across positive-length contacts. The borders have angles 60° or 120°, so the number of acute corners is 6−m.

Keeping the term 3f in the proof of Richter's Lemma 5, equation (13), gives at least m+b−3+3f full-side pairs. Here is a direct count. There are t=n−(m−2)−b−2f interior three-angle junctions by counting angles. Euler's formula gives n−1+t+f elementary internal intervals. Each three-angle junction can spoil at most two of those intervals as full-side pairs. This yields the inequality. In a t-perfect tiling such pairs are disjoint. Indeed each size can occur at most twice, once in each orientation.

For a hexagon of order 12, 13 or 16 we have b ≥ 1 by Richter's proof of (18), Case 1. Thus f ≥ 1 requires at least seven pairs. For orders 12 and 13 there are too few tiles for seven pairs, and at 16 the size budget allows only four. For either quadrilateral b ≥ 1. Otherwise the triangle at an acute corner fills both incident sides. In a parallelogram the same holds at the opposite corner, forcing a two-tile rhombus. In a trapezoid the two acute corners lie on the same side and would force that entire side to lie in both corner tiles. Achieving n−4 or more sizes permits at most four pairs, so again f = 0.

Complete the hexagon to a triangle by adjoining equilateral triangles on alternate sides, the trapezoid by adding one on the side with two obtuse ends, and the parallelogram by adding two on sides incident to the same acute vertex. This step is the reverse of cutting off exposed tiles, as in Richter. These completions work because the new exterior edges extend neighboring sides collinearly or form a 60° corner. Convexity and the positive remaining side lengths give the triangle with the original polygon between the three corner cuts. No six-way vertices are created. Each former boundary vertex in an attached edge simply gains the straight angle of its new neighbor. For the parallelogram the added triangles touch and their sizes sum to the full side. For the hexagon the three added corners are separated by positive lengths.

For the resulting triangle with N tiles draw a vertex inside each tile, join it to its three corners and identify the three board corners through the exterior to a single white vertex. More explicitly, draw an exterior hub with three spokes to the board corners and suppress those degree-two corners. All vertices are trivalent and the graph is bipartite. Its regions correspond to maximal straight segments, including the board sides. Within each tile the three sectors correspond to the three edges. At a junction the two collinear half-edges belong to one region through the straight angle, and the other two segments terminate. At the exterior the spokes keep the three sides distinct. Hence regions follow exactly the continuous straight runs. To see connectivity directly, follow one maximal internal segment. On each side the tiles partitioning it are connected through common endpoints, and at either terminal point both sides meet. Therefore the centers of every two tiles in positive-length contact belong to the same component. Such contacts connect the tiling, as seen by joining interior points with paths avoiding its finite vertex set. The hub belongs to that component as well.

The dual is a simple spherical triangulation. Each edge of the dual connects two distinct segments forming one tile corner. Those segments can meet in at most one point, and only one tile at this point uses both segments in the absence of six-way vertices. Thus there are no parallel edges. Dual degrees are even by bipartiteness. There are N tile faces and N white faces by trivalence on both color classes, so the dual has N+2 vertices by Euler’s formula.

Enumerate all simple Eulerian plane triangulations of N+2 vertices with [plantri 5.5](https://users.cecs.anu.edu.au/~bdm/plantri/plantri55.tar.gz), options `-ba`. Eulerian here means that every vertex degree is even. A simple triangulation of the sphere with more than three vertices is 3-connected, so the default connectivity is appropriate. The map counts match those in the plantri guide under “3-connected plane Eulerian triangulations”. Both face colors are tried as white, and every possible white exterior root is tested. A board side contains half its vertex degree in tiles, hence degree four means two corner tiles touch. For a hexagon completion this is forbidden, for a parallelogram completion it is required on at least one side. The three faces across edges of the root are precisely the corner tiles. Test every choice of the requisite number to remove.

## Linear systems and exactness

Three vertex colors encode the three directions. The coloring is fixed up to permutation by any adjacent pair since all faces are triangles. Assign one scalar per segment, using normalized barycentric coordinates with the three coordinates summing to 1. Use the segment's constant coordinate subtracted from a direction-specific offset, the three offsets summing to 1. Each white junction face has scalar sum zero and the exterior root has sum one. Each tile face has sum equal to its signed side length. The two independent additive shifts of direction classes summing to zero fix two different colors on one face to zero.

Uniqueness follows because the sum of squares of face sums is identical on both color classes. Diagonal terms match by alternation and each edge contributes once on either side. In the homogeneous system every face sum therefore vanishes. Adjacent faces force equality of opposite variables, so the three color constants summing to zero form the entire kernel before fixing the shifts.

The computation uses arithmetic modulo 1,000,000,007 and asserts that each pivot exists after row exchanges. Hadamard's inequality bounds the determinant and every Cramer numerator by 3^(N/2), since the N rows have three ones and the two fixed rows have unit norm. For Cramer numerators the replaced column is a unit vector and expansion on that column gives the bound. The largest N is 22, so even differences of two face sums use numerator at most 6·3¹¹, well below the modulus. Hence zero, equality and sign reversal are decided exactly. For checking two corner lengths summing to the board side a valid equality must also hold modulo the prime. The size threshold for unrestricted t-perfectness is ceil(n/2). A map with a zero tile sum, a same-sign duplicate among the retained tiles or too few absolute sizes cannot correspond to the requested dissection.

## Reproduction

Run `bash exceptions.sh /absolute/path/to/plantri.c` with the extracted 5.5 source, gcc and g++. The tested plantri.c has SHA-256 `dff91dd22812e0344ffeaaa929a5c61b98cb50f35c1b4fa94fcb2b15e7a8085a`. The source is upstream and is downloaded separately. The outputs in `exceptions.log` give exact map and root counts. Only the 14- and 17-tile positive controls have survivors. Run in the triangles directory. The optional script `special.py` uses SymPy 1.14.0 and rewrites `special.json`. It converts a surviving candidate for each control to coordinates, and `small.py` checks their geometry independently from the stored `special.json`. For all exclusions only necessity of the algebraic conditions is used.

| Original board | n | Maps | Roots tried | Survivors |
|---|---:|---:|---:|---:|
| Hexagon | 12 | 466 | 1,895 | 0 |
| Hexagon | 13 | 1,543 | 6,978 | 0 |
| Hexagon | 14 | 4,583 | 23,505 | 3 |
| Hexagon | 16 | 50,116 | 311,954 | 0 |
| Hexagon | 17 | 171,168 | 1,157,077 | 3 |
| Trapezoid | 13 | 185 | 5,180 | 0 |
| Trapezoid | 15 | 1,543 | 49,376 | 0 |
| Parallelogram | 13 | 466 | 12,085 | 0 |
| Parallelogram | 14 | 1,543 | 42,398 | 0 |
| Parallelogram | 16 | 15,374 | 466,592 | 0 |
| Parallelogram | 17 | 50,116 | 1,592,454 | 0 |
| Parallelogram | 20 | 2,024,119 | 73,149,640 | 0 |

Survivors count rooted candidates, prior to identification by symmetry. Root counts already include both face colors and apply only the stated boundary incidence tests.
