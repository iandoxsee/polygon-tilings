# Eleven is the first universal position

**Computer-assisted proof draft.** Let $P,Q$ be nonzero coprime integers. Assume that $X^2-PX+Q$ has distinct roots $\alpha,\beta$ with ratio of infinite order. Put $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. A witness at $n$ is a prime outside $P^2-4Q$ first dividing at $n$ and occurring to odd order.

**Theorem.** Every $n=2^a11^b$ with $a\ge0$ and $b\ge1$ has a witness. By the [counterexamples](low-failures.md), 11 is the least positive index that works for all admissible pairs. The statement holds for either sign of the discriminant.

[Sampling](universal.md#why-one-position-gives-an-infinite-family) reduces this to 11 and 22. The [earlier calculation](../../quartic/eleven.md) treated real roots. To allow complex roots we use **four** conjugates. Their product absorbs the sign of the parameter and the possible old prime, so the same three elliptic curves handle both indices. Most of the argument applies to other conductors too. See the [general calculation](more-covers.md).

![Three curves leave a single test at infinity requiring a second digit.](first-eleven.svg)

## 1. The possible twists

Let $\zeta$ be a primitive eleventh root, $\eta_i=\zeta^i+\zeta^{-i}$, $K=\mathbb Q(\eta_1)$. Use $s=1$ at 11 and $s=-1$ at 22. Set
$$
 z=s(P^2/Q-2),\qquad D_i=P^2-2Q-sQ\eta_i=sQ(z-\eta_i).
$$
The homogeneous cyclotomic factor is the product of $D_i$ for $1\le i\le5$ by pairing inverse roots of unity.

At a prime $\ell$ dividing the product the roots are units, since $\ell\nmid Q$. The order of the reduced ratio is $n/\ell^{v_\ell(n)}$ by cyclotomic reduction. At two this is 11, impossible since the order divides 1 or 3. Away from 11 the order is therefore $n$. Such a prime avoids the discriminant and has the same valuation in $U_n$ since no proper cyclotomic factor vanishes. At failure every valuation of the product away from 11 is even. Only one prime ideal above a given divisor can divide $D_1$ and it has degree one, since the equation determines the reduction of the integral generator $\eta_1$.

The [certificate](first-eleven.gp) checks the power basis, class number one, full unit signatures and total ramification at 11. For $e\in\{0,1\}$ the parity at the latter prime, $11^eD_1$ thus generates a square ideal, as the ramification index is five. Up to squares it is a unit $T$. Test the 32 unit classes (sign and four fundamental units). In increasing order of $\eta_i$, the signs of $T$ have at most one change by linearity. Moreover $11^e T D_1$ must be square locally at two. This depends only on $P^2,Q\bmod8$, since $D_1$ is a unit there and units congruent to one modulo eight are squares. The three possible squares of $P$ are represented by $P=0,1,2$.

For both orientations and both parities the calculation leaves 28 tuples of residues, units and parameters. Each has $T=\pm(1+c\eta_1)$ modulo squares for $c=-1,0,1$, with counts $4,20,4$. Conjugate this identity and multiply any four copies. The common sign and power of 11 disappear.

## 2. The elliptic curves and their ranks

Take $(a,b,d,f)=(\eta_1,\eta_2,\eta_3,\eta_4)$ and $u=\prod_{v\in\{a,b,d,f\}}(1+cv)$. The four conditions give
$$ Z^2=u(z-a)(z-b)(z-d)(z-f). $$
Put $M=u(f-b)(f-d)$ and
$$
 X=M(z-a)/(z-f),\qquad r=u(a-b)(f-d),\quad t=u(a-d)(f-b).
$$
Then $X(X-r)(X-t)$ equals $Z^2 M^2(f-a)^2/(z-f)^4$, giving a point on $E:Y^2=X(X-r)(X-t)$. In particular $X=M$ at infinity in the parameter. The irrational $f$ is never the proposed rational parameter.

Use [full two-torsion descent](two-primes.md#certificate-for-the-upper-bounds). Only primes over 2 and 11 are needed since $rt(r-t)$ is supported over 11. The two Kummer coordinates $X,X-r$ use seven generators each, namely five unit classes, 2 and $2-\eta_1$. Real conditions leave dimension nine. At two the local image has dimension seven. The points $(0,0),(r,0)$ give pairs $(rt,-r)$ and $(r,r(r-t))$. Five further local abscissas in the certificate complete the image, verified using local square tests and independence. The surviving global dimensions are $3,4,3$ for $c=-1,0,1$. Subtracting two for torsion gives the rank bounds $1,2,1$.

## 3. Testing rational parameters at three

Three is inert. Write $\mathcal O$ for the local integer ring. Split $\mathbb P^1(\mathbb Q_3)$ into four residue discs. At $c=0$ take centers $\infty,-2,2,0$ in that order, and otherwise $-c,c,0,\infty$. For $c=0$ the first three centers give global points. For $c\ne0$ the first center does. The script verifies these square roots in $K$. Every center gives two local points with unit ordinates, hence two analytic branches by Hensel lifting.

Let $\mathcal L$ be the 3-adic elliptic logarithm for $dX/(2Y)$, extended by multiplying into the formal group and dividing by the multiplier. As in the [49 argument](forty-nine.md), for each local center $B$ compute its reduction order $m$, the vector $L_B=\mathcal L(mB)/3\bmod3$, and the tangent $D_B$ of the logarithm at the center in the local parameter $w=z-z_0$ or $w=1/z$. The code uses $2D_B$ in span tests, an invertible rescaling. These vectors have five coordinates over the residue prime field. Changing branches negates them.

The known global centers give logarithm vectors of rank equal to the descent bound. At $c=0$ choose the first two as a basis. Thus integral vectors in the rational 3-adic span of global logarithms reduce into the span $S$ of those basis vectors. A denominator divisible by three would contradict independence after clearing and reducing.

* At each global center, $D_B\notin S$. A distinct global solution on the same branch would give an integral vector $(\mathcal L(P(w))-\mathcal L(B))/w$ reducing to $D_B$. Here $P(w)$ denotes the moving elliptic point. This follows by integration of the integral differential since $j-1-v_3(j)\ge1$ for $j\ge2$.
* At each other center except $c=1,\ z=\infty$, the vectors $D_B,L_B$ are independent modulo $S$. A global solution would require $L_B+m(w/3)D_B\in S$ by the same expansion.

At the exceptional center $B$, let $A$ be the global center at $-1$. Both reduction orders are 120. Write $V_C=\mathcal L(120C)/3$ for either point. The vectors are opposite modulo three with the signs in the certificate. For a solution one needs
$$
 V_B+120(w/3)D_B\equiv b V_A\pmod9,\qquad b\in\mathbb Z_3,
$$
because the higher terms of the integrated differential after multiplication by $120/3$ lie in $9\mathcal O$. Hence $b\equiv-1\bmod3$. But $(V_A+V_B)/3$ reduces in ascending powers of $\eta_1$ to $(1,1,0,0,1)$, outside $\langle S,D_B\rangle$. This excludes the whole disc.

The formal parameter $v=-X/Y$ of each multiple is computed modulo 27 via Jacobian addition. For $E:Y^2=X^3+A_2 X^2+A_4 X$, the differential starts with $(1+A_2v^2+O(v^4))dv$. Hence $\mathcal L=v+A_2v^3/3\bmod27$ on $3\mathcal O$. The cubic corrections cancel in the sum since the parameters at the two multiples are opposite modulo nine. The surviving centers give only infinity or a torsion ratio. This proves the theorem.

## Reproduction and limits

Run the [certificate](first-eleven.gp) with PARI/GP 2.17 and compare with [the transcript](first-eleven.txt). Run [the independent audit](audit_first_eleven.py) with Python 3. The latter checks the dyadic classes, descent and local logarithms, using division polynomials instead of Jacobian addition. See also Bruin, *Chabauty methods using elliptic curves*, J. reine angew. Math. **562** (2003), 27–49, and Silverman, *The Arithmetic of Elliptic Curves*, chapters III, IV and X.

The arguments need external mathematical review. Only the counterexamples and conditional sampling implications are formalized here. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, calculations and audit.
