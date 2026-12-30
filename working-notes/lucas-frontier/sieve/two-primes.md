# One descent for 44 and 52

**Computer-assisted proof draft for independent review.** Fix coprime nonzero integers $P,Q$. Let $\alpha,\beta$ be distinct roots of $X^2-PX+Q$ with nontorsion ratio. Take $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. We propose that at every

$$ n=2^a p^b,\qquad p\in\{11,13\},\qquad a\ge2,\quad b\ge1, $$

a prime outside $P^2-4Q$ divides $U_n$ to odd order without dividing any earlier positive-index term.

**Idea.** At $4p$ the primitive part is a product of conjugate factors. Under failure their individual square classes can differ. But their common ambiguity disappears when we multiply **two** of the factors. This puts a rational parameter on an elliptic curve over a number field. Reducing the parameter at three leaves only three types of neighborhoods. In each we know the center exactly. We show that moving away from the center in a rational direction would force an impossible elliptic logarithm.

![Four elliptic covers and three neighborhoods. Eleven pass the first tangent test and one needs another digit.](two-primes.svg)

As in the [proof at 28](twenty-eight.md), sampling with stride $n/(4p)$ preserves the coefficient hypotheses, and a witness on this sample at $4p$ lifts to a witness at $n$ with its valuation unchanged. Indeed the stride uses only primes of $4p$. If raising the reduced ratio to this stride gives order $4p$, the original order must be $n$. The sampled discriminant excludes primes of the stride term. We work henceforth at $4p$.

## 1. Two choices of reference

Set $A=P^2-2Q$, $B=Q$ and $t=A/B=\alpha/\beta+\beta/\alpha$. Let $\zeta$ be a primitive $p$th root of unity,

$$ r_i=2-\zeta^i-\zeta^{-i},\qquad r=r_1,\qquad K=\mathbb Q(r),\qquad g=(p-1)/2. $$

Write $D=A^2-rB^2$. From $\Phi_{4p}(X)=\Phi_{2p}(X^2)$ and the pairing of inverse roots,

$$ \Phi_{4p}(\alpha,\beta)=N_{K/\mathbb Q}(D). $$

The [certificate](two-primes.gp) checks the following field data. The ring of integers is $\mathbb Z[r]$, its class number is one and unit signatures have rank $g$. Each $r_i$ has norm $p$, with $p$ totally ramified. Each $1-r_i$ has norm one, $4-r_i$ is a square, and every $r_i/r$ is a square. The square assertions also follow from the half-angle and sine quotient identities in the real cyclotomic field.

In particular $D$ is a unit above two since $A,B$ are coprime. A prime dividing the norm avoids $Q$, and outside $2p$ it gives exact order $4p$ for the reduced ratio since $X^{4p}-1$ has simple roots. Its valuation in the term is the same by cyclotomic factorization. Also any prime dividing the norm has just one place dividing $D$, of residue degree one, since $r$ must reduce to $t^2$ and generates the ring of integers. Consequently at failure all valuations of $D$ are even except possibly at the place over $p$. Write $e\in\{0,1\}$ for this last parity.

Put $c=1$ if $A,B$ are both odd and $c=0$ otherwise. Then there is a $W\in K$ with

$$ t^2-r=(1-r)^c(-r)^e W^2. \tag{1} $$

Indeed, divide $D$ by $(1-r)^c(-r)^e$. The quotient has even valuations everywhere and is a unit square modulo four locally at two. To see the latter, $D$ is congruent to $1-r$, $1$ or $-r$ there, and $-r\equiv 4-r$ is a unit square modulo four. Pair the quotient with any unit by quadratic Hilbert reciprocity. The odd finite symbols vanish in additive notation by even valuations. At two the quotient defines a split or unramified extension since it is square modulo four. The real sign vector is therefore orthogonal to all unit signatures and hence totally positive in multiplicative notation. Its ideal is square and principal, and full signatures imply that every totally positive unit is square by the unit theorem. Dividing by $B^2$ gives (1).

One useful detail at $p=13,c=1$ is that $e=0$. Indeed $D\equiv1-r\bmod8$ then gives norm one modulo eight. Under failure a class $\pm13$ is impossible.

## 2. Pairing conjugates

Take $j$ as in the table and $\sigma(\zeta)=\zeta^j$, restricted to $K$. Write

$$
 s=\sigma r,\quad b=r+s,\quad f=rs,\quad T=((1-r)(1-s))^c,\qquad \chi^2=rs\text{ in }K .
$$

Multiplying (1) by its conjugate gives a point on

$$ E:\quad Y^2=X(X-Tr)(X-Ts),\qquad
 X=Tt^2,\qquad Y=T^2t\chi^e W\sigma W. $$

Here $T$ is a unit. All four models have good reduction away from $2,p$, since $r-s$ has absolute norm $p$.

| $p$ | $c$ | $j$ | Rank bound over $K$ | $k$ |
|---:|---:|---:|---:|---:|
| 11 | 0 | 2 | 1 | 248 |
| 11 | 1 | 3 | 1 | 240 |
| 13 | 0 | 3 | 1 | 32 |
| 13 | 1 | 5 | 2 | 24 |

Here $k$ is the least common multiple of the orders of the reductions of $E$ at the places over three. A known point is

$$
 G=\begin{cases}
 (4,2\sqrt{(4-r)(4-s)}) & c=0,\\
 (T,T^2) & c=1 .
 \end{cases}
$$

In the last row we also use $H=(T(f-b),T(-3b^2+28b-52))$. The script checks the curve equations exactly.

### Certificate for the upper bounds

Use the full rational 2-torsion descent over $K$, as in [40 and 60](forty-sixty.md). The Kummer injection on $E(K)/2E(K)$ uses the square classes of $X,X-Tr$ with the usual limits at 2-torsion. Outside $2,p$ their valuations are even. Indeed for negative $v(X)$ the cubic gives even valuation of $X$, while for integral $X$ the three roots remain distinct so at most one factor can have positive valuation. Since the class number is one the candidate classes are generated by $-1$, fundamental units and generators of primes above $2,p$.

At each real place the signs must be those of a point on either real component. At each selected finite place $v$ the dimension of the local Kummer image is $l=2$ at odd primes, $l=2+[K_v:\mathbb Q_2]$ at two, by full rational 2-torsion and the finite-index formal group lattice. The script supplies $l$ independent local images by specifying abscissas, checking that the cubic is nonzero and locally square, then testing independence. A square class is represented by valuation parity and residue-unit coordinates modulo squares. For the latter use modulus $\mathfrak p_v$ at odd primes and $\mathfrak p_v^{2v(2)+1}$ at two by Hensel's lemma, normalizing $v$ to integer values.

Intersect the linear conditions by kernel calculations over $\mathbb F_2$. In the four rows the surviving dimensions after real conditions are $9,9,10,10$ and after all local conditions $3,3,3,4$. Subtracting two for torsion gives the asserted upper bounds. Only upper bounds are used.

## 3. Why three neighborhoods suffice

Write $\mathcal O=\mathcal O_K\otimes\mathbb Z_3$, an unramified product, and use reduction in **all** its factors at once. At $p=11$ there is one residue field of degree five. At $p=13$ there are two of degree three, since the order of 3 modulo sign is respectively five and three. The parameter $t$ is rational. There are three cases.

* Near $t=0$, the point reduces to $(0,0)$. Near infinity use $z=1/t$ and the point reduces to the identity. Each of these center points is globally defined.
* If $t$ is a 3-adic unit, replace $t$ by $-t$ if necessary so $t\equiv t_0\bmod3$ with $t_0=2$ for $c=0$ and $t_0=1$ for $c=1$. The equation of $E$ allows this replacement. The point reduces to $G$ or $-G$.

The last assertion needs care at 13. A priori one could get opposite signs in the two residue fields. When $c=1$ we have $e=0$, $W^2\equiv1$ and $\sigma$ exchanges the two places, since $5$ is outside $\langle 3,-1\rangle$ modulo 13. Thus $W\sigma W$ reduces to the same sign in both. When $c=0$, $\sigma$ acts by cubing on both residue fields. Here $s=r(3-r)^2$, so choose $\chi=r(3-r)$. Then

$$ \chi^e W\sigma W\equiv (-r^2)^e W^4\equiv(-1)^e(4-r)^2\pmod3. $$

Taking a square root $d$ of $4-r$ in $K$, the choice $d\sigma d$ of square root of $(4-r)(4-s)$ reduces to $(4-r)^2$. Hence the sign is again global.

The three local coordinates are $t$, $z$, and $t-t_0$ respectively. In each, a hypothetical solution different from the center has displacement $u\in3\mathbb Z_3$ nonzero. The pullback of $dX/(2Y)$ is, up to sign in the local factors,

$$
 \frac{dt}{\sqrt{T(t^2-r)(t^2-s)}} ,
 \qquad
 \frac{dz}{\sqrt{T(1-rz^2)(1-sz^2)}}\quad\text{at infinity}.
$$

These are integral analytic differentials with unit leading coefficient whenever the branch occurs. Indeed the radicands are units and a square root at a point gives a square root on its residue disc by Hensel lifting. At zero or infinity use $Y/t$ or $Yz^3$ respectively to choose the branch. For the point at infinity the latter description is on the parameter chart before mapping to $E$.

## 4. Two digits of the elliptic logarithm

Write $\mathcal L$ for the 3-adic elliptic logarithm with this differential, taken in all the completions. It is a group homomorphism, extending the formal logarithm by multiplying by $k$ then dividing by $k$. Define

$$ V_1=\mathcal L(kG)/3,\qquad
 V_2=(\mathcal L(kH)-\mathcal L(kG))/9\quad\text{in the last row only}. $$

The script checks that these are integral and independent modulo three. Thus they span the rational 3-adic space of global logarithms by the rank bounds. Moreover **every integral vector in this space** is a $\mathbb Z_3$-linear combination of them. A denominator divisible by three in a reduced representation would yield a nontrivial dependence after clearing denominators and reducing. No choice of Mordell–Weil generators is needed.

Here is how to reproduce the precision check. Write $A_2=-Tb$. If $v=-X/Y$ at a point in the formal group then

$$ \mathcal L=v+A_2v^3/3\pmod {27\mathcal O}. $$

Indeed $X=v^{-2}-A_2+O(v^2)$, so the differential starts with $(1+A_2v^2)\,dv$, and higher integrated terms vanish modulo 27 for $v\in3\mathcal O$. Compute $v$ for $kG$ and $kH$ modulo 27 by the standard division polynomials $v=-\phi_k\psi_k/\omega_k$. Their $Y$ coordinates at the inputs are units and $\omega_k$ is a unit since both multiples reduce to the identity. For $V_1$ modulo three only $v/3$ matters. The two formal parameters in the last row agree modulo nine, so their cubic corrections cancel modulo 27 in the difference for $V_2$. For $V_1$ modulo nine the script adds $3A_2(v/3)^3$.

Subtract the logarithm of the global center from that of the proposed point and divide by $u$. Call the resulting integral vector $V$. Integrating the displayed pullbacks on the residue disc shows

$$ V^2 T D_0\equiv1\pmod3,\qquad
 D_0=\begin{cases}
 f& t\equiv0,\\
 1& z\equiv0,\\
 (1-r)(1-s)& t\text{ a unit}.
 \end{cases} $$

Higher terms disappear because $j-1-v_3(j)\ge1$ for $j\ge2$. The certificate tests every nonzero linear combination of the $V_i$ modulo three. The only agreements occur in the last row at infinity with $V\equiv\pm V_1$.

At infinity the expansion through the next digit gives

$$ V=\frac{\pm1}{\sqrt T}\left(1+\frac b6 z^2\right)\pmod{9\mathcal O}. $$

The next term has degree four after division by $z$ and all omitted terms have valuation at least two. Thus with $m=(z/3)^2\bmod3$ equal to zero or one, $V^2T(1-3mb)\equiv1\bmod9$. Since the coefficient of $V_1$ is a unit and that of $V_2$ is divisible by three, this requires

$$ (V_1+3iV_2)^2T(1-3mb)\bmod9
 \quad\text{to be a rational scalar for some }i\in\{0,1,2\}. $$

All six tests fail. In the integral power basis of $r$, each result has a nonconstant coefficient nonzero modulo nine. This excludes every noncentral point. The finite centers $0,\pm1,\pm2$ all give torsion root ratios, and $t$ is finite, proving the proposed result.

## Reproduction and scope

Run `gp -s 128M -fq two-primes.gp` and check for the final success line. See [recorded output](two-primes.txt). The [script](two-primes.gp) contains fixed local inputs, checks their independence and verifies the logarithm tests. Run `python3 -B audit_two_primes.py` for an [independent local calculation](audit_two_primes.py). It uses Jacobian point addition over the integral power basis modulo 27 in place of division polynomials. The rank bounds remain separate inputs. The descent uses standard full 2-torsion Kummer theory and the formal group and division polynomials of Silverman, *The Arithmetic of Elliptic Curves*, Chapters III, IV and X. The approach is elliptic Chabauty over number fields, as in N. Bruin, *Chabauty methods using elliptic curves*, Journal für die reine und angewandte Mathematik 562 (2003), 27–49.

The field and rank calculations, residue signs and 3-adic argument need independent review. There is no Lean certification and no claim that all odd primes satisfy these tests. Ian Doxsee used Astra 6.3 extensively in the research. ChatGPT and Codex assisted with drafting and checks.
