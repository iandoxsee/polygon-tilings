# An exact local criterion for every number of places

[Earlier density theorem](finite-density.md) · [Sign test](two-probes.md) · [Lean](LocalQuartet.lean) · [Kernel log](LocalQuartet-checks.txt) · [Direct check](audit-local-quartet.py) · [Data](audit-local-quartet.txt)

**Paper theorem with selected Lean certificates.** Let $N>30$ be odd, $f=\operatorname{ord}_{\pm N}(2)$ and $r=\varphi(N)/(2f)$. Take unit labels modulo sign and the quartet $(1,2,c,4c)$ with distinct labels. At **both odd centers**, the two digits of local Kummer coordinates distinguish all four local torsion choices at every place above 2. This is independent of unit rank, squarefreeness and the number of places.

For all five centers together at most $11r$ distinct nondegenerate labels $c$ fail this local injectivity condition at some place. The exceptional proportion measured against all $rf$ labels is at most $11/f$. Degenerate quartets account for at most four additional labels. The bound can exceed one at small $f$.

This proves that the local map out of the $2r$ binary correction bits has full rank for these good quartets. The later real sign restriction must still have rank $2r-2$ on that image after allowing for global torsion. Injectivity before the restriction does not imply that rank.

## 1. The exact test

At one place write $a,b,c,d$ for the reductions of the four original traces $\eta_i=\zeta^i+\zeta^{-i}$, before transforming the roots. Here $c$ inside an algebraic expression denotes the third trace. They are distinct, nonzero and different from one. Write $A(i,j)=j/(i+j)$ and
$$
 R=A(a,c)+A(b,d),\quad T=A(a,d)+A(b,c),\quad S=A(a,b)+A(c,d).
$$
Here $R,T,S$ denote digits. The center adds the same digit $h$ to all three. At infinity and the even centers $h=0$. For the latter, products of four $2\pm\eta_i$ are squares by the sine identities. At $-1$ use $h=w$ and at $+1$ use $h=w+w^2$, where
$$
 w=\sum_{i=a,b,c,d}1/(1+i).
$$
These follow from the digit of $\eta_i+1$ and $(\eta_i-1)(\eta_i+1)=\eta_{2i}+1$ using the original characteristic-zero traces.

The two columns are $(R+T,R+h+1)$ and $(R+h,R+S)$. The first is zero exactly when $ab=cd$ and $h=0$. In fact, over a field write $D(a,b,c,d)=c/(a-c)+d/(b-d)$. Then
$$
 (D(a,b,c,d)-D(a,b,d,c))(a-c)(b-d)(a-d)(b-c)
   =(b-a)(c-d)(ab-cd),
$$
$$
 (D(a,b,c,d)+1)(a-c)(b-d)=ab-cd.
$$
Apply these identities in characteristic two. Permuting to $(a,d,c,b)$ tests the second column, and $(a,c,b,d)$ tests their sum, up to invertible coordinate changes. Thus a nonzero correction disappears precisely when
$$
 h=0\quad\text{and}\quad (ab=cd\ \text{or}\ ad=bc\ \text{or}\ ac=bd).
$$
For $(a,b,c,d)=(x,x^2,y,y^4)$ this means $x^3=y^5$, $x=y^3$ or $xy^3=1$. At a fixed place $x$ is fixed, and $y$ ranges injectively as the spectator label varies. These equations give at most $5+3+3=11$ labels there. Taking the union over all places proves the count for all centers at once.

## 2. Why neither odd center loses a bit

Suppose one product equality holds. Denote the common product by $q$ and the sums of the two pairs by $u,v$. We have $u\ne v$, since otherwise the two monic quadratics with the given sum and product coincide. The expression
$$
 w=\frac{u}{1+q+u}+\frac{v}{1+q+v}
$$
is zero just when $q=1$, and equals one just when $uv=(1+q)^2$. Vanishing of either odd twist requires one of these alternatives.

The traces $x,y$ have exact degree $f\ge5$ over the binary field since $N\le2^f+1$. In the three cases the products $q$ are respectively $x^3,y^7,y^{-2}$, none of which can be one. This excludes $w=0$.

For $w=1$ the following table gives the two pairs by exponents of $t$. The last column is $uv+(1+q)^2$, multiplied in the last row by $t^9$.

| Equality | $t$ | Pairs | Polynomial |
|---|---|---|---|
| $x^3=y^5$ | $y^2/x$ | $(5,10),(3,12)$ | $t^{30}+t^{22}+t^{17}+t^{13}+t^8+1$ |
| $x=y^3$ | $y$ | $(3,4),(6,1)$ | $t^{14}+t^{10}+t^9+t^5+t^4+1$ |
| $xy^3=1$ | $y$ | $(-3,1),(-6,4)$ | $t^{14}+t^{10}+t^9+t^5+t^4+1$ |

In the first row $t^5=x,t^3=y$, so $t$ also has degree $f$. The degree-14 polynomial factors into polynomials of degrees at most four. The degree-30 polynomial has only two factors in our displayed factorization of degree greater than four, both of degree ten. Their binary coefficient encodings in increasing degree order are 1627 and 1747. See **factorizations** in Lean.

Both degree-ten factors are irreducible. The Lean check **noSmallFactors** verifies inverses of $t^{2^j}+t$ modulo each factor for $1\le j\le5$. This excludes every irreducible divisor of degree at most five. Thus if either factor vanishes it is the minimal polynomial. Let $D_0=0,D_1=Z,D_{j+2}=ZD_{j+1}+D_j$. The Lean calculation **differentOrders** gives the following remainders.

| $m$ | $j$ | $D_j(t^3)\bmod m$ | $D_j(t^5)\bmod m$ |
|---|---|---|---|
| 1627 | 341 | 0 | nonzero |
| 1747 | 41 | 0 | nonzero |

Since $D_j(z+z^{-1})=z^j+z^{-j}$, a zero at either trace is equivalent to $N\mid j$. In each row this condition holds for $y=t^3$ and fails for $x=t^5$. Both traces came from roots of the same order, a contradiction. This closes the small-degree gap.

## 3. Joint density and audit

Combine with [the first terminal estimate](finite-density.md) at gap two. For $N\ge 2^{(1/2+\delta)f}$ and fixed $0<\delta<1/2$, the proportion failing either local injectivity or nonzero first terminal vector at any of the five centers, including degenerate labels, is at most
$$
 \frac{11}{f}+\frac{4}{rf}+N^{-2\delta/(1+2\delta)+o(1)}.
$$
It tends to zero, with no assumption of independence. This applies for instance to $N=2^m-1$ as $m$ grows. The starting square classes, arithmetic conditions on the curve and global sign restriction remain separate requirements.

The direct check uses explicit binary fields and a primitive root trace at each conductor. Across 18 split and nonsplit examples it checks 2,392,515 label-place combinations, evaluating all three distinct digit twists. There were no odd-center losses. Of 12,629 distinct valid conductor-label combinations, 11,344 passed both local injectivity and the first terminal test simultaneously at all five centers. They are not a count of proven Lucas indices.

The Lean file checks the field identity for a column, the two tests on $w$, the factorizations and the indicated Dickson computations. The interpretation in cyclotomic fields and the density argument are on paper.
