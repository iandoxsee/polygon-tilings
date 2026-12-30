# The six rational parameters at 13

**Computer-assisted proof draft for independent review.** A missing odd primitive divisor forces a square up to sign and a possible factor 13. We classify the rational parameters giving all four of these square classes at once. The only nondegenerate parameter left is $-3/2$. It explains both why index 13 can fail and why the same exception disappears at 169.

Let $P,Q$ be coprime nonzero integers with distinct characteristic roots $\alpha,\beta$ of nontorsion ratio. Write

$$U_0=0,\qquad U_1=1,\qquad U_{j+2}=P U_{j+1}-Q U_j.$$

A witness at $n$ is a prime outside $P^2-4Q$ that divides $U_n$ to odd order and divides no earlier positive term.

**Proposed result.** At every $n=2^a13^b$ with $a\ge0$, $b\ge1$, there is a witness except exactly at $n=13$ with $(P,Q)=(\pm1,2)$. This includes 26, 169 and 338 for every sequence under these hypotheses, with real or complex roots.

![Five curves, eight residue classes each. The only nondegenerate survivor is minus three halves.](thirteen.svg)

## 1. The stronger statement and its consequence

Let

$$F(T)=T^6+T^5-5T^4-4T^3+6T^2+3T-1.$$

We claim that for $t\in\mathbb Q$,

$$
 F(t)\in\{1,-1,13,-13\}\mathbb Q^{\times 2}
 \quad\Longleftrightarrow\quad
 t\in\{-2,-3/2,-1,0,1,2\}. \tag{1}
$$

The values in order are $1,-1/64,1,-1,1,13$. No square condition on the numerator of $t+2$ is assumed here.

To see the application, put $s=1$ at $n=13$ and $s=-1$ at $n=26$. Pairing inverse roots of unity gives

$$
 \Phi_n(\alpha,\beta)=Q^6 F(t),\qquad
 t=s(P^2/Q-2)=s(\alpha/\beta+\beta/\alpha)
$$

for the homogeneous cyclotomic polynomial. No divisor prime of this integer divides $Q$, by coprimality. Two is excluded since a primitive 13th root cannot have trace zero or one in characteristic two. At any divisor prime $\ell\ne13$, the reduced ratio has order $n$ by separability of $X^n-1$. Consequently $\ell$ avoids the discriminant, occurs first at $n$, and has the same valuation in $U_n$ by cyclotomic factorization. Failure forces (1).

The five integer possibilities force a root of unity for either sign. At $t=-3/2$ one gets $P^2/Q=1/2$ for index 13 and $7/2$ for index 26. The fractions on the left are reduced. Only the former has square numerator, giving $(\pm1,2)$. These pairs have nontorsion ratio since its trace is rational and nonintegral. Indeed $U_{13}=-1$.

Now apply [sampling](index-reduction.md). Use base index $i=13$ for odd $n$ and $i=26$ for even $n$, at stride $r=n/i$. The sampled coefficients are $\alpha^r+\beta^r,Q^r$, still coprime by reduction at the primes of $Q$. The ratio remains nontorsion. For $r>1$ the second coefficient cannot be 2. A sampled witness avoids the sampled discriminant $(P^2-4Q)U_r^2$. If its original order was $d$, then $d/\gcd(d,r)=i$. Every prime of $r$ divides $i$, so $d=ri$, and division by $U_r$ preserves the valuation. This proves the asserted consequence of (1).

## 2. Five square classes for a linear factor

Take $\zeta=e^{2\pi i/13}$, $\eta_j=\zeta^j+\zeta^{-j}$ and $K=\mathbb Q(\eta_1)$. Then $F$ is the minimal polynomial of $\eta_1$, the integer ring is $\mathbb Z[\eta_1]$ and the discriminant is $13^5$. The Minkowski bound $6!\sqrt{13^5}/6^6<10$ proves class number one. Indeed 2, 3, 5 and 7 have residue degrees $6,3,2,6$ by their orders modulo sign at 13, so no prime ideal has norm below ten.

Write $t=A/B$ in lowest terms. The norm of $D=A-B\eta_1$ is $B^6 F(t)$. Any prime dividing it is coprime to $B$. Reduction of $D$ thus prescribes the residue of $\eta_1$ in the prime field, giving exactly one divisor place, of residue degree one. Under the square-class hypothesis all ideal valuations of $D$ are even except possibly at $\pi_1=2-\eta_1$ over 13. Let $e$ be the latter parity. In particular $D$ is a unit at two.

The six units
$$
 -1,\qquad 1+\sum_{i=1}^{(r-1)/2}\eta_i\quad(r=3,5,7,9,11)
$$
give all unit classes modulo squares. Their sign bits at the six embeddings indexed by $j=1,\ldots,6$ are $1$ and $\lfloor rj/13\rfloor\bmod2$ by the sine quotient formula. The binary matrix has full rank, so the claim follows from Dirichlet's unit theorem. Among the 64 products with binary exponents only the empty product $v$ has $v^{63}=1\bmod4$, checked in both scripts. A unit square modulo four must satisfy this congruence, since the multiplicative residue group at two has order 63. Thus a global unit square modulo four locally at two is a global square.

Choose $h_c$ by the following table. Each $h_c(\eta_1)$ is a unit, of norm $1,1,1,-1,-1$ in the indicated order.

| $c$ | $h_c(X)$ | Condition |
|---:|---|---|
| $-1$ | $1-X$ | $A,B$ odd and $B\equiv A\pmod4$ |
| $0$ | $1$ | $4\mid B$ or $A\equiv2\pmod4$ |
| $1$ | $1+X$ | $A,B$ odd and $B\equiv-A\pmod4$ |
| $2$ | $-3-2X$ | $B\equiv2\pmod4$ |
| $3$ | $X$ | $4\mid A$ |

Up to a sign $D/h_c(\eta_1)$ is square modulo four. In the second row use that $2+\eta_1$ is square by halving the root-of-unity exponent. The same observation makes $\pi_1$ the negative of a square modulo four. Choose $\delta=\pm1$ making $D/(\delta h_c(\eta_1)\pi_1^e)$ square modulo four. Its ideal is square, so by class number one it is a unit times a square. The unit is therefore square modulo four at two and hence square globally. Conjugating gives

$$
 A-B\eta_j=\delta h_c(\eta_j)(2-\eta_j)^e W_j^2,\qquad W_j\in K.
$$

## 3. Four factors produce an elliptic curve

Multiplying four such equations removes $\delta$ and $B$ modulo squares. It also removes the factor above 13 because $(2-\eta_j)/(2-\eta_1)$ is square in $K$ by the sine quotient formula, taking an odd representative of $\pm j$ modulo 13. Put $(a,b,d,f)=(\eta_1,\eta_2,\eta_3,\eta_4)$ and $u=\prod_{j=1}^4 h_c(\eta_j)$. We obtain

$$ Z^2=u(t-a)(t-b)(t-d)(t-f),\qquad Z\in K.$$

Define $M=u(f-b)(f-d)$, $r=u(a-b)(f-d)$ and $v=u(a-d)(f-b)$. Then

$$
 X=M\frac{t-a}{t-f},\qquad Y=M(f-a)\frac{Z}{(t-f)^2}
 \quad\text{give}\quad E_c:\ Y^2=X(X-r)(X-v).
$$

The denominator is nonzero. We use the point at $t=\infty$ as well, with $X=M$.

| $c$ | Descent dimension | Rank bound $R$ | Known rational parameters |
|---:|---:|---:|---|
| $-1$ | 4 | 2 | $1$ |
| $0$ | 4 | 2 | $\infty,2,-2$ |
| $1$ | 4 | 2 | $-1$ |
| $2$ | 3 | 1 | $-3/2$ |
| $3$ | 3 | 1 | $0$ |

**Upper bounds.** Use full 2-torsion descent over $K$. The Kummer map on $E_c(K)/2E_c(K)$ uses the classes of $X,X-r$ with the usual limiting values at 2-torsion. The three differences among $0,r,v$ are supported at 13 since every conjugate difference has absolute norm 13. Away from 2 and 13, a negative valuation of $X$ is even by the equation, and for integral $X$ at most one factor is divisible. Thus each class lies in the span of the six units, 2 and $\pi_1$, giving 16 binary variables.

At each real embedding require the sign pair to occur on one of the two real components. Explicitly, writing $h,k,j$ for the negative-sign bits of $r,v,v-r$, the sign bits $x_1,x_2$ of $X,X-r$ satisfy
$$
 (\neg h\lor j)x_1+(h\lor k)x_2=0\quad\text{in }\mathbb F_2
$$
by ordering the three roots. This leaves dimension 10. At two the local image has dimension $6+2=8$ by the finite-index formal group lattice and full rational 2-torsion. The [certificate](thirteen.gp) supplies eight local points per curve and checks their Kummer images independent, hence spanning. Each abscissa is given by six base-eight digits padded on the left, in ascending powers of $\eta_1$. It verifies local squareness of the cubic and computes the square classes by valuation parity and unit residues modulo squares at modulus eight. Intersecting with the dyadic image gives the displayed dimensions. Subtract two for rational 2-torsion to get the rank bounds.

**Points for the lower bounds.** The known parameters give points by substitution, using the same square classes at $2,-2$ as above. For $c=\pm1$ the single parameter supplies only one direction. Two additional points found by searching small coefficients in the conjugate basis have abscissas
$$
 X=M\left(-\eta_1-\eta_2+[c=1]\eta_3-\eta_5\right).
$$
We use one on each of those curves. The [Python audit](audit_thirteen.py) supplies all nine ordinates explicitly and checks the equations exactly in $\mathbb Z[\eta_1]$ after clearing denominators. The next calculation proves that the points span up to finite index.

## 4. Eight neighborhoods at seven

Seven is inert, so its residue field $k$ has dimension six over $\mathbb F_7$. A rational parameter reduces to just eight possibilities in $\mathbb P^1(\mathbb F_7)$. Take centers $0,\pm1,\pm2,\pm3,\infty$, replacing 2 by $-3/2$ in row $c=2$ because these agree modulo seven. Put $z=t-t_0$ at a finite center and $z=1/t$ at infinity.

The curves have good reduction. The local ordinates at all centers exist and are units by direct checks. Each sign choice extends analytically on the corresponding disc. Write $P(z)$ for a branch, $P_0=P(0)$, and $\mathcal L$ for the elliptic logarithm with differential $dX/(2Y)$. The common multiplier $m=58654$ sends all center points and the two extra global points to the kernel of reduction. Compute in $k$
$$
 L_0=\mathcal L(mP_0)/7\bmod7,\qquad D_0=\frac{1}{2Y(0)}\frac{dX}{dz}(0)\bmod7.
$$
Changing branch reverses both signs. The formal parameter $-X/Y$ gives the logarithm modulo 49 on the kernel of reduction. Indeed on integrating an integral differential at step seven the terms of degree $j\ge2$ have valuation at least $j-v_7(j)\ge2$.

Let $S$ be the span over $\mathbb F_7$ of the corresponding logarithm vectors at the known parameters and extra global points. Each row has $\dim S=R$. The lifted integral vectors thus span the full $\mathbb Q_7$-space of logarithms of $E_c(K)$ by the rank bound. Every integral vector in this space reduces into $S$. Otherwise, expressing it in an independent subset of these lifts and clearing powers of seven gives a nontrivial relation modulo seven.

Both scripts check the following dimensions for each row, listing the known centers first.

| $c$ | $\dim(S+\langle D_0,L_0\rangle)$ at the eight centers |
|---:|---|
| $-1$ | 3 4 4 4 4 4 4 4 |
| $0$ | 3 3 3 4 4 4 4 4 |
| $1$ | 3 4 4 4 4 4 4 4 |
| $2$ | 2 3 3 3 3 3 3 3 |
| $3$ | 2 3 3 3 3 3 3 3 |

At a known center, $L_0\in S$ and $D_0\notin S$. A second global point on the branch with $0\ne z\in7\mathbb Z_7$ would give
$$
 (\mathcal L(P(z))-\mathcal L(P_0))/z\equiv D_0\pmod7.
$$
Integration gives the congruence since $j-1-v_7(j)\ge1$ for $j\ge2$. The left side would be integral and in the global logarithm space, impossible. At every other center a global point on the disc would give
$$
 \mathcal L(mP(z))/7\equiv L_0+m(z/7)D_0\pmod7.
$$
The left side must reduce into $S$. The right side cannot, by the dimension $R+2$. This exhausts the eight discs. Taking the finite known parameters from all five rows proves (1).

## Verification and scope

Run `gp -s 128M -fq thirteen.gp` and `python3 -B audit_thirteen.py`. The [GP output](thirteen.txt) uses 99 for infinity. GP uses Jacobian coordinates modulo 49. Python uses division polynomials with the same multiplier, and checks that the resulting points reduce to the identity. It reuses the same dyadic abscissas but computes the unit classes directly. For a dyadic unit $x$ write $x^{63}=1+2a\bmod8$. The first six coordinates are $a\bmod2$. When they vanish, squareness is equivalent to $\operatorname{Tr}(a/2)=0$ over the residue field by solving $z^2+z=a/2$ and lifting. For additivity on all units the script adds the off-diagonal quadratic terms in the power basis to the trace of the high bits. Multiplication sends $(a,b)$ to $a+b+2ab$ modulo four. Polarization accounts for the off-diagonal terms and the binary carries cancel the diagonal terms by $\operatorname{Tr}(v^2)=\operatorname{Tr}(v)$.

This uses elliptic Chabauty as in N. Bruin, *Chabauty methods using elliptic curves*, J. reine angew. Math. **562** (2003), 27–49. See Silverman, *The Arithmetic of Elliptic Curves*, Chapters III, IV and X for the group law, formal logarithm and descent. The argument requires external review and has no Lean certification. It treats the specified family of indices. Sampling here does not allow additional odd prime factors in the stride. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematical argument, checks and writing.
