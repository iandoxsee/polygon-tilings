# A seven-row certificate for the missing multiplier 7

This is a partial result for the [single-prime problem](scaling.md). It gives sufficient conditions on the prime support and proves that each passing support works for **all** its exponents. It leaves an unbounded range of potential exceptions when the subgroup in §1 is small. The argument uses the projective centered function and the nonvanishing in [Mixed digits §§2–4](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/mixed-digit.md), and the endpoint method of [the calculation at 15](check_leaf15.py).

## 1. Statement

Let $m>1$ be odd, $7\nmid m$, and $d=\operatorname{rad}(m)$. Use
$$
 T_m(x,u)=\sum_{m/4<j<m/2,\ (j,m)=1}
 \big(\lfloor jxu/m\rfloor-\lfloor jx/m\rfloor\big)\pmod2,
 \qquad \delta_s G(x)=G(sx)+G(x).
$$
For a prime $p>11$ dividing $d$, set
$$
 E=\operatorname{lcm}_{r\mid d/p}\operatorname{ord}_r(4),
 \qquad H=\langle4^E\rangle\subset\mathbb F_p^\times,\qquad
 h=[\mathbb F_p^\times:H].
$$
Here $r$ ranges over primes and the empty lcm is one.

**Theorem.** There exist $x$ and an odd positive unit $u$ modulo $m$ with $\delta_2\delta_7 T_m(x,u)=1$ whenever one such prime $p$ passes the binary test in §3. A sufficient analytic condition is
$$
             2(p-11)>h^{13/2}(10\sqrt p+11).                 \tag{1}
$$

The exact [checker](check_leaf7.py) verifies the symbolic certificate and finds 284 passing prime supports among the 301 odd primes other than 7 through 2000, and 3832 passing two-prime supports among 4278 using primes through 500. These are counts under the sufficient binary test. The computation does not classify failures of the sign test.

## 2. Auxiliary level and zero slice

Suppose the sign test vanishes identically. Taking $x=(m/d)y$ and folding the periodic, reflection-symmetric summand shows the same at $d$, as in [the argument at 5](affine5.md). Set $K=7d$ and use the centered function $F(x,z)=j_K(c,e)$ on the projective coordinates of $c/e$ at $d$ and 7 respectively. Here $x$ denotes the tuple of coordinates in $\prod_{r\mid d}\mathbb P^1(\mathbb F_r)$. We recall the formulas needed, with $F$ evaluated projectively including poles,
$$
 F(x,z)=F(-x,-z)=F(2/x,2/z),
 \qquad
 F(x,z)+F(2x,2z)=F(x-1,z-1)+F(1-1/x,1-1/z).                \tag{2}
$$
In each slot the value at infinity is the sum of its finite entries. An infinite slot at $r$ can also be replaced by zero while multiplying all other coordinates by $r$. The verification in [the auxiliary-level setup](affine5.md) works unchanged at 7. We use the modular input that $F(x,z)+F(2x,2z)$ has nonzero full mixed additive difference on the affine product at $K$.

Put $f(x)=F(x,0)$ and $D(x)=f(x)+f(2x)$. On affine inputs $x=7b\bmod d$,
$$
 f(ux)+f(x)=T_{7d}(14b,u)=\delta_7 T_d(2b,u).
$$
The first equality is the centered comparison, the second follows by allowing and then deleting multiples of 7 and folding. All units at $d$ lift. Taking $\delta_2$ and using the factor move at infinite coordinates gives $D(x)=D(S(x))$, where $S(x)$ is the set of slots at zero or infinity. In particular
$$
 f(-x)=f(x)=f(4x)=f(14/x).
$$
For $A(x)=F(x,1)$ and $G(x)=F(x,3)$ the remaining rules are
$$
 A(x)=D(1-x)+f(2-2/x),\quad F(x,2)=A(2/x),\quad
 G(2/x)=G(x),\quad F(x,\infty)=f(2/x).
$$
The first uses (2) at $z=0$ followed by negation and swap.

**If $f$ is independent of the $p$-slot, so is every slice.** Indeed this already holds for $A$, the slice at 2, their negatives and infinity. Summing over the projective line at 7 then makes $G(x)+G(-x)$ independent of that slot. At $z=4$, (2) gives
$$
 G(-x)+A(2x)=G(x-1)+A(1/x-1).
$$
Thus $G(x)+G(x-1)$ is independent of the $p$-slot. Sum $d/p$ consecutive translates. The other coordinates return, and the step at $p$ is nonzero. The resulting difference is constant on the finite $p$-line, hence zero by summing over its odd length. This proves constancy for finite entries, and the infinity sum gives the same value there. Independence of every slice contradicts the modular input.

## 3. The binary test

For a pair $u=(a,b)$ write $u(x)=ax+b$. Its projective root is infinity for $a=0$. Use the following twelve edges, representing unordered pairs of primitive rows. The table gives the rows by their linear forms, with the constant form 1 representing $(0,1)$.

| First row | Second rows |
|---|---|
| $1$ | $x-2, x-1, x, x+1$ |
| $x-1$ | $2x-3, 2x-1, 4x-3$ |
| $x$ | $2x-1, 2x+1, 4x-1$ |
| $2x-1$ | $3x-2, 3x-1$ |

The twelve vertices have distinct projective roots modulo $p>11$, since every pairwise determinant has magnitude at most 11. Write $\lambda$ for discrete log modulo $h$ relative to any generator of $\mathbb F_p^\times$, so its kernel is $H$. For each $a\in\mathbb F_p$ avoiding the eleven finite roots, form a binary vector with twelve blocks of length $h$. In the block for $u,v$ put a single 1 at
$$
                         \lambda(u(a))-\lambda(v(a)).
$$
The test passes when the span of these vectors contains $e_0+e_i$ for every $1\le i<h$ in the first block alone, corresponding to $1,x-2$. Either orientation of an edge gives an equivalent test.

## 4. Producing the edges

Write $R_z(t)$ for the sum of the four entries in (2) with $x=t$. Write $L(t)$ for the sum of $F(t,z)$ over all eight projective entries at 7. Add the following seven zero expressions,
$$
 R_3(1/(1-x))+R_4(1/(1-x))+R_4((1-x)/x)+R_5(1/x)
 +R_5((1-x)/x)+L(1/(1-x))+L((1-2x)/x).
$$
Expansion by §2 cancels every $G$ and leaves 16 terms $f(wu/v)$ and 12 terms $D(S(u/v))$. The endpoint pairs of the $f$ terms are exactly the table. No new endpoints occur for $D$. The only two terms with the endpoint $x-2$ are
$$
                   f(7/(x-2)),\qquad D(S((x-2)/(x-1))).     \tag{3}
$$

For reproducibility, the checker normalizes a $G$ argument by choosing the lexicographically smaller primitive matrix between $t$ and $2/t$, up to sign. For $f$, remove the signed gcd of each row of its matrix, making the first nonzero coefficient positive. Keep the absolute ratio $w$ of those gcds. Order the primitive rows lexicographically, replacing $w$ by $14/w$ when swapping. Remove each power of 2 in the numerator or denominator of $w$, adding one $D$ for the same row pair per factor. For $D$ only the unordered primitive row pair matters. Cancel duplicates in bits. Every substitution has determinant supported on 2 and 7 and works at every prime of $d$.

## 5. Extracting independence from the test

Denote the other projective coordinates by $y$. For each $y$ the function $a\mapsto f(a,y)$ on units at $p$ is constant on cosets of $H$, by $f(4x)=f(x)$ iterated $E$ times. For fixed other inputs, evaluate §4 at the generic $p$-entries of §3. Every $D$ term is constant across those entries. Each edge gives one function of its label, incorporating its scalar factors and all terms on that edge. If the test passes, combine the rows to obtain $e_0+e_i$ in the first block. The combination uses an even number of rows since each row has one bit in that block. Thus the constant terms drop out. By (3) the first edge has just one $f$ term, and its matrix permutes all other slots. It follows that
$$
                       f(a,y)=U(y)\quad(a\ne0,\infty).
$$

Write $B(y)=f(0,y)+U(y)$ and $D'(S)=D(S\cup\{p\})+D(S)$ for $p\notin S$. Global negation gives $B(-y)=B(y)$. By the definition of $D$,
$$
                         B(y)+B(2y)=D'(S(y)).                 \tag{4}
$$
Compare a generic row of the original identity with the row at $a=2$. Every term away from the leaf is unchanged. In (3) replace $f(7/(x-2))$ by $f(2(x-2))$ and parametrize the other coordinates by $y=2(x-2)$. This gives
$$
                           B(y)=D'(S(y/(y+2))).               \tag{5}
$$
For any subset of the other primes choose $y$ zero on that subset, and one elsewhere. Then $S(y)$ is exactly the subset. Both $2y/(2y+2)$ and $(-y)/(-y+2)$ have that same support, including at 3, since at the nonzero entries their values are $1/2$ and $-1$. Thus (5) gives $B(2y)=B(-y)=B(y)$. Equation (4) proves $D'=0$ everywhere. Now (5) gives $B=0$, and infinity follows by summing the finite line. This proves independence of $f$ at $p$, a contradiction by §2.

## 6. A uniform sufficient condition via character sums

If the binary test fails, duality gives a bit function $b_e$ on the labels for each edge such that the sum of their values vanishes on every generic row, with $b_e$ nonconstant on the first edge. On the abstract group $(\mathbb Z/h)^{11}$ of labels $t$ at the finite vertices (constant vertex given label zero), put
$$
                    W(t)=(-1)^{\sum_e b_e(t_u-t_v)}.
$$
Only the first edge involves $x-2$. Averaging over that vertex alone bounds the absolute mean of $W$ by $1-2/h$. Its normalized complex Fourier coefficients have sum of absolute values at most $h^{11/2}$ by Parseval and Cauchy–Schwarz.

On the actual $p-11$ rows $W$ is identically 1. Each nonconstant character of the abstract group restricts to a multiplicative character of order $h$ evaluated on a product of the eleven distinct linear forms with exponents in $[0,h-1]$, not all zero. The product is not an $h$th power, even up to constants. The standard Weil bound for multiplicative character sums over a polynomial with at most eleven distinct roots gives at most $10\sqrt p$ in absolute value on the full field. Removing the exceptional entries costs at most 11. Expanding $W$ gives
$$
                   2/h\le h^{11/2}(10\sqrt p+11)/(p-11).
$$
This contradicts (1) and completes the proof. The same estimate works for any such binary test with a leaf and $k$ finite vertices, replacing 11 by $k$ and 10 by $k-1$.
