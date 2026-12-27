# Seven-piece Mondrian partitions

**Research note for review.** We consider partitions of an integer W by H rectangle into exactly k pairwise noncongruent integer rectangles, parallel to the axes. Interchanging the two sides of any piece gives a congruent piece. Defect D is largest area minus smallest. Use +∞ if there is no legal partition. The square limit below takes the lower limit as the side tends to infinity. In the rectangular version the shorter side tends to infinity and we can require nonsquare boards.

These are proposed results, with no claim of priority. [Dalfó, Fiol, López and Martínez-Pérez](https://arxiv.org/abs/2007.09643) established the unique seven-piece real pattern up to symmetry, used directed graphs and successive strips, and excluded perfect integer squares through eight pieces (Corollary 6.1). The seven-box coordinates here come from [O’Kuhn and Slaughter, Section 2](https://arxiv.org/abs/2610.19193). They prove the square upper bound and optimality within one parametrization. Here we treat arbitrary layouts with exactly seven pieces. Their Conjecture 1 explicitly says seven pieces, although the displayed symbol M is also used for the unrestricted problem. We use the fixed-seven interpretation throughout.

**Proposed result.** With exactly seven pieces, the lower limit of the minimum defect is **280 for squares** and **8 for nonsquare rectangles**. The lower bounds apply to all layouts in the respective limits. We prove no finite cutoff here.

![A seven-piece rectangle of defect eight, with exact dimensions](seven.svg)

For variable counts, [perfect squares](https://github.com/platers/mondrian-problem) and [perfect nonsquare rectangles](https://github.com/FreemanSlaughter/perfect-mondrian) are now known. Their dilations give unrestricted lower limit zero.

## 1. Why a continuous limit controls the integer problem

Take the distinct horizontal levels as vertices of a directed graph, ordered bottom to top. A rectangle contributes an edge i→j from bottom to top. An entire level can include several disjoint horizontal segments. Let t be its coordinate divided by H, with extreme values 0 and 1. An edge e has normalized height hₑ = tⱼ−tᵢ and normalized width wₑ. Across each interior level total width entering equals total width exiting, by taking sections just above and below. Total flow from bottom to top is one. The analogous statement holds on interchanging the axes.

Before scaling, all levels are integral. Take a generic vertical line through the interior of the desired horizontal edge and sum heights from the bottom. The other axis is identical. Every interior vertex has incident edges in both directions. For any sequence with k fixed, W,H → ∞ and D bounded, areas divided by WH tend to 1/k. Both normalized dimensions of each piece are therefore bounded away from zero. Parallel edges would give equal heights and widths differing by at most D divided by their common physical height, eventually less than a unit. Similarly a degree-two interior level would give equal widths and eventually equal heights. Thus we may assume a simple graph with every interior degree at least three. The number v of its vertices satisfies 3(v−2)+2 ≤ 2k. Pass to a subsequence with fixed graph, edge indexing and convergent normalized dimensions.

For equal limiting areas we necessarily have wₑ = 1/(k hₑ). The flow equations are the critical equations for

    Σ over edges i→j of log(tⱼ−tᵢ).

This function is strictly concave on the convex region where all edge gaps are positive, with only the two terminal levels fixed. Its negative Hessian has quadratic form Σ(zⱼ−zᵢ)²/(tⱼ−tᵢ)² and is positive definite because every vertex reaches a terminal. Thus a positive critical point is unique. It is permissible for unrelated levels to agree in the limit. A candidate with a strict level inversion cannot occur for the given ordering.

### An explicit error estimate

Use h,w for the equal-area critical values and h′,w′ for an actual partition with this graph. Set

    δ = h′/h − 1,   η = w′/w − 1,   e = k h′w′ − 1 = δ+η+δη

componentwise. The dot product of either unit flow with either list of level differences is 1, by telescoping. Thus Σδ = Ση = Σδη = 0. Put M=WH and m=(k−1)D/M. Then |eᵢ| ≤ m and ∥e∥₂ ≤ k√k D/(2M) since the components have mean zero and range kD/M. In detail, averaging (max e−eᵢ)(eᵢ−min e) ≥ 0 gives the stated variance bound.

For m < 1, put S=Σδ²/(1+δ). We have

    S = Σδ e/(1+δ) ≤ m √[S(k+S)],     S ≤ k m²/(1−m²).

The equality uses Σδη=0, and the inequality uses Σ1/(1+δ)=k+S. In particular δ, and likewise η, are O(D/M) for fixed k as m → 0. The physical dimensions therefore differ from their limiting proportions times the corresponding board dimension by O(D/H) for widths and O(D/W) for heights.

**Integrality principle.** Any rational linear relation between normalized limiting widths and 1 holds exactly for physical widths and W eventually. The corresponding statement holds for heights and H. On squares relations may mix both. Clear denominators and use that an integer tending to zero is eventually zero. Repeated limiting heights are therefore impossible since the corresponding limiting widths also agree. The principle applies to a rational subspace by taking a finite basis of defining equations.

## 2. The seven-piece reduction by hand

With k=7 the graph has at most six vertices. Enumerate all subsets of seven distinct increasing pairs with the above degree and direction tests. There are 12 possibilities, seven up to reversing the whole order. In the table, ij denotes the directed edge i→j.

    01 02 03 12 13 23 34     reflect the subgraph on levels 0 to 3
    01 02 03 12 13 24 34     interchange 2 and 3
    01 02 03 12 14 23 34     survives
    01 02 04 12 13 23 34     reflect the subgraph on levels 0 to 3
    01 02 12 13 14 23 34     survives
    01 02 12 13 23 24 34     reverse all
    01 12 13 23 24 34 45     reverse all

Each indicated symmetry forces repeated limiting gaps by uniqueness. Local reflection holds levels 0,3 fixed and reflects internal levels in their midpoint, reversing their labels. The internal equations are independent of the outside. The interchange works because the domain imposes inequalities only at edges. For k≤4 there is no graph. For k=5,6 the same enumeration gives the four-vertex graph missing 03, the complete four-vertex graph or the first graph with a terminal edge appended. Reversal of the four-vertex part forces repeated gaps in each case.

For the first and second survivors respectively, the interior levels are as follows with z = √19.

    ( (8−z)/15, 3/5, (8+z)/15 )
    ( 1/2−z/14, (8+z)/21, (13+z)/21 )

Substitution verifies the reciprocal balances. The gaps and their normalized reciprocals give, up to exchanging axes, the following paired dimensions at p/q = r/s = z, divided by W=15q and H=21s.

| Piece | Width | Height |
|---|---|---|
| 1 | 8q+p | 8s−r |
| 2 | 7q−p | 3(7s+r)/2 |
| 3 | 7q+p | 3(7s−r)/2 |
| 4 | 8q−p | 8s+r |
| 5 | 9q | 5s |
| 6 | p−q | 5(s+r)/2 |
| 7 | p+q | 5(r−s)/2 |

Every column including its board dimension lies in a two-dimensional rational subspace. Thus the integrality principle gives **exactly this table**, with independent parameters on the two axes, for every sufficiently late member of the sequence. No assumption about the physical placement of the rectangles is needed. Since 15q, 9q and 14q are integers, q is integral, then so is p. Similarly 21s,5s force s integral, then r integral with r ≡ s modulo 2.

Conversely these dimensions are realizable when the ratios are close to z. Put a=7q−p, b=6q, c=7q+p, d=8s−r, e=d+5s, f=3(7s+r)/2. The boxes, in order (left,bottom,right,top), are

    (a,0,W,d) (0,0,a,f) (0,f,c,H) (c,e,W,H)
    (b,d,W,e) (a,d,b,f) (b,e,c,f).

The four bands, bottom up, contain (2,1), (2,6,5), (2,6,7,4), (3,4). For 4<p/q,r/s<5 all endpoints are correctly ordered.

## 3. Lower bounds and examples

Set E=pr−19qs and F=ps−qr. After subtracting the mean area 45qs, the seven areas become

    −E+8F,  (−3E−21F)/2,  (−3E+21F)/2,  −E−8F,  0,
    (5E+5F)/2,  (5E−5F)/2.

If F is nonzero the second and third pieces alone give D ≥ 21. Otherwise D=4|E|. In this case p/q=r/s, so E cannot vanish by irrationality of √19, and E is even since r ≡ s modulo 2 and ps=qr. This proves the lower bound 8.

For a square, W=H forces q=7t and s=5t with t integral. The two ratios p/q and r/s both approach √19. More precisely, 5p−7r is an integer linear combination of physical dimensions that vanishes at their common normalized limit, since there 5q=7s and the two ratios agree. The error estimate makes this integer eventually zero. Thus p=7l and r=5l with l integral of the same parity as t. Now D=140|l²−19t²| ≥ 280, since the norm is even and nonzero.

These arguments apply to a subsequence of any putative unbounded sequence of counterexamples with both dimensions tending to infinity. They therefore prove both liminf lower bounds.

For attainment write p=g l, q=g t, r=h l, s=h t, so F=0 and D=4gh|l²−19t²|. Use the following two families for j ≥ 0.

| Canvas | (g,h) | l + t√19 | Initial board | D |
|---|---|---|---|---|
| Square | (7,5) | (13+3√19)(170+39√19)ʲ | 315 × 315 | 280 |
| Rectangle | (1,2) | (170+39√19)ʲ⁺¹ | 585 × 1,638 | 8 |

The first family is the construction of O’Kuhn and Slaughter. Multiplication by the norm-one unit sends (l,t) to (170l+741t,39l+170t). It preserves the required parity, the norms −2 and 1 respectively and the interval 4 < l/t < 5. Thus Section 2 gives partitions in both cases. Pieces with different areas cannot be congruent. The only equal-area pairs are (1,4), (2,3), (6,7). Their widths differ within each pair. Comparing a width to the opposite height shows that a rotation would require g/h equal to 1, 3/2 or 5/2 respectively, all excluded. This proves attainment.

Run `python3 check.py` in this directory to reproduce the graph list and to check the first 20 partitions in each family, including area, coverage and noncongruence. The limiting argument is mathematical.
