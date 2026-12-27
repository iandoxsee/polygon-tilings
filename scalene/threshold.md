# A 60° construction below the printed threshold

This is a 60° adaptation of [Harries's semigroup argument](https://github.com/jphme/math-problems/blob/54ff4bcaf9bffedf80a4fecab7cc6cabb904a294/progress634/progress634.tex#L1027) for 120° tiles. His example (32,45,67) with multiplier 9 already improves [Zhang v4, Conjecture 2](https://arxiv.org/abs/2512.22696v4). Here the comparison is with Zhang's **Theorem 5 and Conjecture 3**. The theorem provides a sufficient threshold. The conjecture, read by analogy with Conjecture 2 for a fixed tile, asserts necessity as well.

Take a primitive integral scalene tile with a < b and c² = a²+b²−ab. Put R = ⌈b/a⌉. Every equilateral triangle of side mab with integer m ≥ 3R admits a tiling by m²ab copies.

Work in unit coordinates at 60°. Put x=c² and y=ab. Take the trapezoid with corners (0,0), (x+y,0), (x,y), (0,y). Join (a²,0) to both top corners. The two new edges have lengths ac and bc by the metric u²+uv+v². The three pieces are copies of the tile at scales a,b,c. Each can be subdivided by a triangular grid. This is Zhang's basic trapezoid.

Increase x to rab. The extra width is

    rab−c² = (b−a)a + (ra−b)b.

For r ≥ R both coefficients are nonnegative. Extend the vertical end by strips of width a or b. Each is a parallelogram of leg ab and angle 60° tiled by copies paired along c, since the corresponding a by b parallelograms stack to length ab. Stacking the resulting trapezoids with successive short bases rab, (r+1)ab, … gives any positive integral multiple of ab for the leg.

In units of ab use the triangle (0,0), (m,0), (0,m). Choose u=v=R, w=m−u−v ≥ R. Draw rays from (u,v) in directions (1,0), (0,−1), (−1,1) until they hit the sides. The three trapezoids have short base and leg (w,v), (u,w), (v,u) in some order. Apply the construction to each. The count follows by area.

For (a,b,c)=(45,77,67), m=6 works. Theorem 5 gives 3⌈(a²+b²−a−b)/(ab)⌉=9. The tile has an angle incommensurable with π since twice the cosine of the angle opposite a is rational and nonintegral, whereas a rational multiple of π would give an algebraic integer. This example therefore contradicts the necessity reading for this tile. It gives no minimality assertion.

There are infinitely many examples. Take t positive and divisible by 3, s=3t+1, u=2st+t², v=s²−t², w=s²+st+t². Set (a,b,c)=(v,u+v,w). Expanding gives c²=a²+b²−ab. A prime common to u,v cannot divide t, hence divides 2s+t and s²−t², forcing it to divide 3. But v is 1 modulo 3. The ratios b/a approach 15/8, so R is eventually 2 while the printed ceiling tends in argument to 15/8+8/15 strictly between 2 and 3. As above, primitivity and the rational nonintegral double cosine put these scalene examples in the required angle class.

The fixed 120° tile (3,5,7) has a [reported construction at m=4 and exclusion at m=3](https://github.com/ElVec1o/erdos_634_proof#readme), results 27 and 45. Its small multipliers need separate treatment.
