# A second calculation for the two curves at index 32

This checks the rank bounds and local exclusions in [the index 32 proof draft](thirty-two.md). The [standalone script](independent_32.py) uses Python's standard library. It shares the curves, candidate points and proposed local abscissas with the original calculations. It computes the actual classes and local logarithms by different methods.

| Quantity | $T=1$ | $T=2(1-c)$ |
|---|---:|---:|
| Pairs of global classes before imposing signs | 1024 | 1024 |
| After all four real tests | 64 | 64 |
| After the dyadic test as well | 16 | 16 |
| Number of points after reduction at five | 644 | 608 |
| Initial residue discs, counting both ordinates | 4 | 6 |
| Surviving coordinates modulo 25 | 6 | 20, 24 |
| Surviving negative squares modulo 25 | 6 | 24 |

## Choosing a basis without a class group calculation

Use $u^4-4u^2+2=0$. The polynomial is Eisenstein at two, with discriminant $2048$. Its power basis is integral at two because the valuations of the four terms of $\sum_{i=0}^3 a_i u^i$ for $a_i\in\mathbb Q_2$ are distinct modulo one when nonzero. Thus integrality requires each $a_i\in\mathbb Z_2$. No other prime can divide the index, so $\mathcal O_K=\mathbb Z[u]$. The field is totally real. The Minkowski bound $4!\sqrt{2048}/4^4<5$ leaves ideals of norm at most four. There is no ideal of norm three since the polynomial has no root modulo three. The sole prime at two is $(u)$, so all the remaining ideals are principal.

For the unit part, take the four elements $1+\xi$ with $\xi\in\{\pm u,\pm(u^3-3u)\}$. Their product is $-1$. Each has just one negative embedding and these embeddings are different, since just one conjugate of $u$ is below $-1$. The signatures therefore realize all four binary dimensions. The unit theorem gives only four dimensions of units modulo squares. Adjoin the fifth class $u$ for the one allowed prime. Its odd valuation proves independence. This gives $32$ classes for each component of the descent.

## Local tests on the two descent coordinates

Use the square classes of $X$ and $X-r$ on $Y^2=X(X-r)(X-t)$ as in the main note. At each real place the script orders $0,r,t$ by exact signs, enclosing each real root of the quartic between two rationals. On the bounded component, a factor is positive precisely when its root is leftmost. On the unbounded component both are positive. The limiting square classes at the branch points are those of the adjacent component.

For the dyadic test, $(u^4)=(2)$ implies $(u^9)=(4u)$. In the integral basis the quotient is computed by reducing the constant coefficient modulo eight and the other three coefficients modulo four. Indeed the ideal is generated additively by $4u,4u^2,4u^3,-8+16u^2$. All $256$ units are enumerated by requiring odd constant coefficient. They give eight different squares. Since $v_u(2)=4$, Hensel's lemma makes every unit congruent to one modulo $u^9$ a square. Thus after separating valuation parity, multiplication of the normalized residue by all eight squares and comparison of the resulting cosets gives an exact square-class test.

In each twist we test the six proposed dyadic abscissas by squaring in this ring. The $64$ subset products of their images are distinct. They exhaust the local image by the dimension-six formula in the main argument. Of the $64$ global pairs that pass the real tests, $16$ have a dyadic image in this list. Consequently the rank is at most $\log_2(16)-2=2$, using the two dimensions of rational two-torsion. This argument uses no assumption that the displayed global points generate a saturated subgroup.

## Computing the two-dimensional space at five

The script checks irreducibility of the quartic modulo five by trying every linear and quadratic factor. It verifies good reduction and counts the points on each curve over $\mathbb F_{625}$. It works modulo $25$ on Jacobian coordinates, representing affine coordinates by $X/Z^2,Y/Z^3$. For each point, one doubling and successive additions of the original point reach the first multiple $k$ with $Z=0\bmod5$. The checks require that all intermediate operations give valid points, that $k\mid M$, and that $X,Y$ at the last step are units. The formal parameter there is $-XZ/Y$. Multiplying it by $M/k$ gives the parameter at the desired multiple modulo $25$, since the formal group law is addition to first order at infinity.

The two log vectors modulo five, after dividing out the first five, are $(4,3,0,0),(1,0,2,4)$ on the first curve and $(2,0,0,2),(0,4,2,0)$ on the second. The script checks their independence in each case. Thus the global rank is also at least two. A point in the reduction kernel has logarithm in the $\mathbb Q_5$-span of the two global logarithms, since the rank bound gives a relation after multiplication by some nonzero integer. The kernel has no torsion, as the formal logarithm is an isomorphism on the parameter ball $5\mathcal O_{K,5}$. Dividing out the least coefficient valuation in a nonzero linear combination leaves a nonzero residue by independence. This proves the leading-direction assertion even if the multiplier used to obtain the relation is divisible by five.

For each admissible residual ordinate we recompute the Jacobian multiple on **all five** coordinate lifts. The observed differences agree with the differential $dX/(2Y)$, and the next-digit direction is outside the two-dimensional space at every survivor. The script also checks the exclusion for poles. As in the main proof the uniqueness argument beyond the first digit uses that same differential at the first digit where two rational coordinates differ. Residue $20$ is excluded because its valuation is one, incompatible with $x=-(Q/H)^2$.

Run with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B independent_32.py
~~~

This is an independent computational check within the same paper proof. It does not supply a separate proof of the two-descent or formal group theorems. Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the argument and checks.
