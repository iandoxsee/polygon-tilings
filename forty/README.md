# Forty congruent scalene triangles cannot tile an equilateral triangle

**Proposed proof for review.** Rotations and reflections are allowed. A tile vertex may lie in the interior of another tile's edge. All segments below are straight. The proof excludes the 40-tile entry in Table 1 of Michael Beeson's [*Tiling an Equilateral Triangle*, v4](https://arxiv.org/abs/1812.07014v4). The focus of this argument is the pair of local obstructions in Section 4. Priority has not been established.

## 1. The only candidate

The classification of Laczkovich quoted in Section 1 of Beeson leaves three possibilities for a scalene tile. The 30°–60°–90° case is impossible. With sides 1, √3, 2, area forces the outer side to be √80, which cannot be a sum of these lengths. For the other two cases the tile has an angle γ of 60° or 120° and commensurable sides. Scale the sides to relatively prime integers a, b, c, where c is opposite γ. Theorem 7 and Corollary 1 of Beeson, using Harries's divisibility theorem, give

    40 = m²ab,       X = mab,       c² = a² + b² ∓ ab,

where X is the outer side and m is a positive integer. For m = 1 the factor pairs are (1,40), (2,20), (4,10), (5,8). For m = 2 they are (1,10), (2,5). Checking both signs gives just **(a,b,c) = (5,8,7)**, with γ = 60° and X = 40.

The rest of the proof is elementary and concerns this tile alone. Write α, β, γ for the angles opposite 5, 8, 7. Since 2 cos α = 11/7, α is an irrational multiple of π. Otherwise twice its cosine would be a rational algebraic integer. Also α + β = 120°. Any collection of tile angles adding to a rational multiple of π must therefore contain equally many α and β.

## 2. What happens at a corner

Each corner has exactly one γ. At a junction strictly inside an outer side, the angles are either α, β, γ or three copies of γ. The corner tile has boundary edges 5 and 8. Its opposite edge of length 7 ends on two different board sides. The tiles across it cannot extend their edges past either endpoint, since the line there leaves the board. Thus they cover the segment by whole edges. Only a single 7 fits.

The second tile must swap α and β at the two endpoints, since neither angle can occur twice at a boundary junction. The two tiles form a parallelogram, leaving a 60° angle at each endpoint for the next boundary tile. This is the corner argument used in Beeson's Lemma 7.

## 3. Two boundary words

On one outer side let i, j, k count edges of lengths 5, 8, 7 and let s = i+j+k. A 5 or a 7 contributes one β on this side, and an 8 or a 7 contributes one α. Each angle has at most s−1 available junctions. In addition, at an 8 end the interior corner partner takes the β slot, and at a 5 end it takes the α slot. If there are e₈ ends of length 8 and e₅ ends of length 5, then

    i+k ≤ s−1−e₈,       j+k ≤ s−1−e₅,
    j ≥ 1+e₈,           i ≥ 1+e₅.

Solving 5i+8j+7k = 40 with i,j ≥ 1 gives (2,2,2) or (5,1,1). Neither permits two 8 ends. Since the three corners supply exactly three 8 ends, each side has one, and consequently its counts must be (2,2,2). Read from the 8 end to the 5 end. Neither the second nor the penultimate edge can be a 7, as each must carry a γ at the end next to a corner tile. This leaves exactly

    A     8   5   7   7   8   5
    B     8   8   7   7   5   5

## 4. Two blocked segments

Use coordinates (u,v) in unit directions meeting at 60°, so squared length is u²+uv+v². The large triangle has vertices (0,0), (40,0), (0,40).

**Segment principle.** Suppose tile edges exactly cover a straight segment on one side. If the edges on its other side cannot run past either endpoint, their lengths sum to the segment length. Indeed every open subinterval away from the finitely many vertices has to be matched by a collinear edge. Edges on that side have disjoint relative interiors. This permits all intermediate split contacts.

### Word A forces an impossible length 7

Place an A side along the base from left to right. The last two boundary edges have lengths 8 and 5 and meet at J = (35,0). Put Q = (27,0). The corner tile's third vertex is K = (32,8), so its partner has fourth vertex L = (27,8). The tile on QJ has γ at J, hence third vertex P = (30,5) on the interior of JL.

![Blocked segment in word A](forty-A.svg)

The segment QP has length 7. Its continuation beyond Q leaves the board. Its continuation beyond P enters the interior of the corner partner. The opposite side must therefore be a single edge of length 7. But the tile on QJ has α at Q, and the boundary 7 immediately before Q must have β there. The remaining tile at Q has γ. A 7-edge cannot meet γ at an endpoint. This excludes A on any side.

### Word B forces an impossible length 14

Every side must now have word B. At (0,0) take the bottom side to start with 8,8 and the other side with 5,5 when read away from the corner. The corner parallelogram has fourth vertex R = (8,5). The second 8 and the second 5 each meet a forced γ next to the corner tile, so both their tiles have third vertex R.

![Blocked segment in word B](forty-B.svg)

Their two 7-edges join P = (16,0) to R and R to Q = (0,10). Since R is the midpoint, PQ is a straight segment of length 14. Neither end can be extended inside the board. The only way to write 14 as a sum of 5, 7 and 8 is 7+7. Yet at P the second 8 contributes α and the next boundary 7 contributes β. The remaining tile must have γ at P, so it cannot start with a 7-edge along PQ. This excludes B and completes the proof. □

The congruence hypothesis matters. Without it, divide one side of a unit equilateral triangle into 40 equal intervals and join the division points to the opposite vertex. The 40 triangles are scalene, since no interval straddles the midpoint symmetrically and each base is shorter than both other sides.

## 5. A general short-end rule

The obstruction in Section 4 has a local form that avoids listing the two words. Let the primitive sides be a < c < b with γ = 60° opposite c and α/π irrational. Suppose the only way to express 2c as a sum of tile edges is c+c. Read along a board side starting with the shorter corner edge a. **The first three edges, if present, must all be a or b.**

Work in the same axial coordinates at the corner, with b horizontal and a on the other axis. The corner pair fills the parallelogram with fourth vertex R=(b,a). In fact the hypothesis on 2c also forces a single c to match a c. As in Section 2, both second tiles begin at γ. Denote the second length on the a side by d and write Q=(0,a+d). That tile has its opposite c-edge from Q to S, where S=(a,a) if d=b and S=R if d=a.

* If d=b, S is strictly inside the parallelogram edge from (0,a) to R. Continuing QS enters the corner partner.
* If d=a and the second horizontal edge has length a, the second horizontal tile has vertices (b,0), (b+a,0), (b,b). Continuing QS past R enters that tile through the interior of its vertical edge.
* If d=a and the second horizontal edge has length b, its opposite c-edge goes from R to (2b,0). Since R is the midpoint of the segment joining Q to (2b,0), the two edges give a blocked length 2c.

In every case the opposite side begins with a c-edge at Q. The two tiles incident there along that edge use α and β, so the next boundary edge must start at γ. This proves the rule.

In particular the rule holds whenever a ≥ 4. Indeed, an alternative expression for 2c, after cancelling any c-edges, would give jc = ℓa+kb with j=1 or 2 and 0 ≤ k < j. As c² ≡ b² modulo a and gcd(a,b)=1, we have a dividing j²−k², one of 1, 3 or 4. The only remaining possibility a=4, j=2, k=0 would imply c even, impossible since b is odd and c² ≡ b² modulo 4.

For the 40-piece case every side has two 5-edges, two 8-edges and two 7-edges by Section 3. From the 5 end the rule requires three non-7 edges. From the 8 end Section 2 requires two more. Only four are available. This gives a second way to finish the proof.

The [larger computation](../scalene/argument.md) includes a separate 173-node certificate for the 40-piece case and a classification of scalene counts through 134.
