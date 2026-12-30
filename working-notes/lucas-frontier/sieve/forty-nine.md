# Four conjugates cover 49 and 98

**Computer-assisted proof draft for independent review.** Take coprime nonzero integers $P,Q$ with distinct characteristic roots $\alpha,\beta$ of nontorsion ratio. Put $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime outside $P^2-4Q$ that first divides the sequence at the specified positive index, to odd order.

**Proposed result.** There is a witness at every $2^a7^b$ with $a\ge0$, $b\ge2$. Together with the [separate proof at 28](twenty-eight.md) this covers all indices involving seven and no other odd prime above 14. The endpoint matters. At $P=3,Q=5$ we have $U_{14}=-3\cdot71\cdot13^2$, and both 3 and 71 occur earlier.

It suffices to treat 49 and 98. Apply the [sampling identity](index-reduction.md) with stride $7^{b-2}$ for odd indices and $2^{a-1}7^{b-2}$ for even ones. The sampled coefficients are coprime by reduction at the primes of $Q$, and nontorsion persists. An order $d$ of the original ratio becomes $d/\gcd(d,r)$ at stride $r$. Since the stride uses only primes of the target base index, the original order must be the base index times $r$. The sampled discriminant is $(P^2-4Q)U_r^2$, so no valuation is lost in lifting a sampled witness.

**Idea.** A missing witness leaves an unknown square class at seven and an unknown sign. Multiplying four conjugate factors removes both ambiguities. The product gives an elliptic curve over a field of degree 21, but its rational points over that field have at most three independent logarithms. A rational parameter can reduce at three in only four ways. Comparing the logarithms with the tangent in each of these four neighborhoods rules out every nondegenerate parameter.

![Four neighborhoods at three for each of the three choices of conjugates.](forty-nine.svg)

## 1. A common square class calculation

Put $s=1$ for 49 and $s=-1$ for 98. Write

$$
 \eta_i=\zeta^i+\zeta^{-i},\quad \zeta=e^{2\pi i/49},\quad K=\mathbb Q(\eta_1),\quad
 t=s(P^2/Q-2),\quad D_i=P^2-2Q-sQ\eta_i=sQ(t-\eta_i).
$$

Indices $i$ run through units modulo 49 up to sign. The norm of $D_1$ is $\Phi_n(\alpha,\beta)$ for the indicated $n$, by pairing inverse roots. For the even case use $\Phi_{98}(X)=\Phi_{49}(-X)$. No norm divisor divides $Q$, and two is excluded since a primitive 49th root in characteristic two cannot have trace zero or one. At every prime outside $2,7$ dividing the norm, the reduced ratio has exact order $n$ by separability of $X^n-1$. Thus it avoids the discriminant, and its valuation agrees with the valuation in $U_n$ by cyclotomic factorization. The equation $D_1=0$ on reduction fixes the residue of the integral generator $\eta_1$ in the prime field. Only one place can divide, with residue degree one.

Under failure all ideal valuations of $D_1$ are therefore even except possibly the one at $\pi=2-\eta_1$ over seven. This prime is totally ramified. Write $e$ for the exceptional parity. The fields at two and three are unramified of degree 21, as both primes have order 21 modulo sign at 49.

### Why the class group causes no ambiguity

Use the 21 units $-1$ and

$$ E_r=1+\sum_{i=1}^{(r-1)/2}\eta_i,
 \qquad 3\le r<49,\quad r\text{ odd},\quad 7\nmid r. $$

Their sign bits at $\eta_1\mapsto\eta_j$, $1\le j\le24$, $7\nmid j$, are one for $-1$ and $\lfloor rj/49\rfloor\bmod2$ for $E_r$ by the sine formula. The [certificate](forty-nine.gp) checks that the binary matrix has rank 21. These units consequently represent all unit square classes and a totally positive unit is a square by Dirichlet's unit theorem. The prime-power circular unit index formula (Washington, *Introduction to Cyclotomic Fields*, Chapter 8) gives odd class number of $K$. Indeed the circular units contain our units, so their index in all real units is odd by the same sign calculation. Thus an ideal whose square is principal is principal.

### The twice-odd case

If $Q\equiv2\bmod4$ then $D_1\equiv1+2\eta_1\bmod4$ for either sign. A failure gives $D_1=\pi^e V W^2$ for a unit $V$ and $W\in K$. Since $\pi$ is totally positive, the real signs of $V$ are those of $D_1$. In the order of increasing $\eta_j$ its negatives form an initial or final segment because $D_1$ is linear. For each such segment the inverse sign matrix gives $V$ modulo squares. Then

$$ ((1+2\eta_1)V\pi^e)^{2^{21}-1}\equiv1\pmod4 $$

is necessary. Indeed the product is a unit square modulo four, and every unit raised to $2^{21}-1$ is one modulo two. The script checks both parities for both orientations and all lengths from zero through 21. None of the 88 tests passes.

### The remaining parities

Set $c=0$ when $4\mid Q$ or $P$ is even. For odd $P,Q$, take $c\in\{-1,1\}$ congruent to $sQ\bmod4$. Then, for some $\delta=\pm1$ common to all conjugates,

$$ D_i=\delta(1+c\eta_i)(2-\eta_i)^e W_i^2,\qquad W_i\in K. \tag{1} $$

Indeed $1\pm\eta_1$ are units by their norms. When $4\mid Q$, $D_1\equiv1\bmod4$. For even $P$ we have $D_1\equiv-Q(2+s\eta_1)\bmod4$. The element $2+\eta_1$ is a square (square the trace of a square root of $\zeta$ in the same cyclotomic group), and $2-\eta_1\equiv-(2+\eta_1)\bmod4$. For odd coefficients $D_1\equiv-(1+c\eta_1)\bmod4$. In all cases choose $\delta$ so that $D_1/(\delta(1+c\eta_1)\pi^e)$ is locally square modulo four at two.

This quotient has even valuations everywhere. Pairing it with any unit by quadratic Hilbert reciprocity gives trivial finite symbols. At odd places use the even valuations, and at two a unit square modulo four defines a split or unramified quadratic algebra. Its signs are therefore orthogonal to all unit signatures. By full signature rank it is totally positive. Its ideal is square with principal square root by odd class number, and the remaining totally positive unit is square. This proves (1) by conjugation.

## 2. The quartic covers

The ratios $(2-\eta_i)/(2-\eta_1)$ are squares in $K$ by the sine quotient identity, choosing odd representatives for $i$. Take four distinct conjugates $a,b,d,f$ of $\eta_1$ and put $u=\prod_{v\in\{a,b,d,f\}}(1+cv)$. Multiplying (1) makes the sign, the power of $sQ$ and the product of the four prime generators all squares. This forces

$$ Z^2=u(t-a)(t-b)(t-d)(t-f)\qquad(Z\in K). $$

For $M=u(f-b)(f-d)$ the map

$$ X=M\frac{t-a}{t-f},\qquad Y=M(f-a)\frac{Z}{(t-f)^2} $$

gives $E:Y^2=X(X-r)(X-v)$, where $r=u(a-b)(f-d)$ and $v=u(a-d)(f-b)$. The denominator cannot vanish for rational $t$. Use these choices, with indices specifying $a,b,d,f$ in order.

| $c$ | Indices | Upper bound on rank over $K$ | Known global centers |
|---:|---|---:|---|
| $-1$ | $1,2,10,16$ | 1 | $1$ |
| $1$ | $1,2,3,5$ | 1 | $-1$ |
| $0$ | $1,2,3,5$ | 3 | $\infty,2,-2$ |

For $c=\pm1$ the product at $t=-c$ is $u^2$. For $c=0$ the leading coefficient is one, the factors at 2 are in the same square class, and the negatives of the factors at $-2$ are squares. Thus both points at each stated center are defined over $K$.

### Reproducing the rank bounds

Use the full 2-torsion Kummer injection on $E(K)/2E(K)$ via $X,X-r$, using the usual limiting classes at 2-torsion. The differences of the four conjugates are supported at seven by factoring cyclotomic differences, also checked in the script. Away from two and seven both coordinates have even valuations. Indeed if $X$ has negative valuation, the cubic shows this valuation even, and otherwise at most one factor is divisible at the place. By odd class number every such class is a product of the 21 unit classes and the generators 2 and $\pi$. Thus the initial dimension for a pair is 46.

At each real embedding use the signs of the bounded and unbounded components of the cubic. This leaves dimension 25. At two the local image has dimension $21+2=23$ by full 2-torsion and the finite-index formal group lattice. The script provides 23 local points per curve and verifies that their classes are independent, hence span. Abscissas are given by 21 base-eight digits padded on the left, read in ascending powers of $\eta_1$. The cubic is checked to be locally square. Valuation parity and residue-unit classes modulo squares at modulus eight give the local classes by Hensel lifting. Intersecting the real constraints with the local image leaves dimensions $3,3,5$ respectively. Subtract two for torsion. We need no further condition at seven.

## 3. Four neighborhoods at three

All models have good reduction at three. Use the completion of $K$ at three with integer ring $\mathcal O$, residue field $k$ of degree 21 over $\mathbb F_3$, and elliptic logarithm $\mathcal L$ with differential $dX/(2Y)$. A rational $t$ reduces in $\mathbb P^1(\mathbb F_3)$. Choose centers for the four discs as follows.

| $c$ | Centers | Order $m$ of each reduced center point |
|---:|---|---:|
| $-1$ | $1,-1,0,\infty$ | 5230232656 |
| $1$ | $-1,1,0,\infty$ | 5230214020 |
| $0$ | $\infty,2,-2,0$ | 5230214020 |

The script uses 99 for infinity, with local coordinate $z=1/t$. At finite center $t_0$ use $z=t-t_0$. None of the factors vanishes modulo three at these centers because the conjugates have degree 21 upon reduction. For each center the elliptic ordinate is a unit and has two local choices of sign. Its square root extends analytically on the disc by Hensel's lemma. Choose either branch, writing $P_0$ for the center point. Set

$$
 L_0=\mathcal L(mP_0)/3\bmod3,\qquad
 D_0=\frac{1}{2Y(0)}\frac{dX}{dz}(0)\bmod3
 \quad\text{in } k.
$$

The script doubles and adds in Jacobian coordinates modulo nine. At $mP_0$ it uses the formal parameter $-X/Y$ for the logarithm modulo nine since the point reduces to the identity. More explicitly, powers $j\ge2$ in an integral differential after integration at step 3 have valuation at least $j-v_3(j)\ge2$. It also computes the derivative up to the invertible factor two, irrelevant for spans. Changing branch negates both vectors.

The $L_0$ from the known global centers are tested over $\mathbb F_3$. Their rank is exactly the upper bound $R$ in §2. Hence the corresponding integral logarithms divided by three span the $\mathbb Q_3$-space generated by all global logarithms, of dimension at most $R$. Moreover every integral vector in that space reduces into their $\mathbb F_3$-span $S$. Otherwise clearing denominators in its expression in those vectors would give a nonzero dependence modulo three.

For a known global center the script checks $\dim(S+\langle D_0\rangle)=R+1$. If a second global point with rational parameter existed in that disc on the same branch, then

$$ \frac{\mathcal L(P(z))-\mathcal L(P_0)}{z}\equiv D_0\pmod3. $$

This follows by integration for $0\ne z\in3\mathbb Z_3$, since $j-1-v_3(j)\ge1$ for $j\ge2$. The left side is integral and in the global logarithm space, a contradiction.

At each other center the check gives $\dim(S+\langle D_0,L_0\rangle)=R+2$. A global point on the disc would now require

$$ \mathcal L(mP(z))/3\equiv L_0+m(z/3)D_0\pmod3. $$

The left side again reduces into $S$, impossible by the dimension check. Thus only the known centers survive. The original parameter is finite, and each $t=\pm1,\pm2$ gives a root of unity for either value of $s$. This proves the proposed result.

## Verification

[A Python audit](audit_forty_nine.py) checks the dyadic data and [a second script](audit_five_logs.py) checks the logarithms by division polynomials. Run `gp -s 512M -fq forty-nine.gp`. The [certificate](forty-nine.gp) should reach its final success line as in the [recorded output](forty-nine.txt). The rank argument adapts [40 and 60](forty-sixty.md). The elliptic Chabauty method is described by N. Bruin, *Chabauty methods using elliptic curves*, J. reine angew. Math. **562** (2003), 27–49. See also Silverman, *The Arithmetic of Elliptic Curves*, Chapters III, IV and X for the group law, formal logarithm and descent.

This is a proof draft with computational inputs. The assembly has no Lean verification or external review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, computations and writing.
