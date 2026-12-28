---
title: "Primitive divisors of odd multiplicity at Lucas indices of totient eight and their multiples"
author: "Ian Doxsee"
subtitle: "Working proof and finite certificates for independent review"
geometry: margin=0.9in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. Statement and proof idea

Fix coprime integers $P>0$ and $C\ne0$ with $D=P^2+4C>0$. Let
$$
 U_0=0,\qquad U_1=1,\qquad U_{j+2}=P U_{j+1}+C U_j .
$$
The standard Lucas parameters are $(P,Q)=(P,-C)$. A prime is **primitive** at $N$ if it divides $U_N$ and divides neither $D$ nor any earlier positive-index term.

**Proposed theorem.** Let $L\in\{15,16,20,24,30\}$ and $N=Lw$ where $w$ is a positive integer and every prime factor of $w$ divides $L$, allowing $w=1$. There is a primitive divisor at $N$ occurring to odd multiplicity, with exactly one exception:
$$
              P=2,\qquad C=1,\qquad N=30 .
$$

The five starting indices are exactly those with $\varphi(L)=8$. For clarity the theorem covers the following indices with $i,j,k\ge0$.

| Starting index | Indices covered |
|---|---|
| 15 | $15\cdot3^i5^j$ |
| 16 | $16\cdot2^i$ |
| 20 | $20\cdot2^i5^j$ |
| 24 | $24\cdot2^i3^j$ |
| 30 | $30\cdot2^i3^j5^k$ |

**Why parity?** The primitive divisor theorem of Bilu, Hanrot and Voutier [1] guarantees a primitive divisor beyond 30. Even multiplicity could still leave a square product. At the Pell exception the sole primitive prime is 31, occurring twice. A primitive prime of odd multiplicity at the largest index of a product of distinct terms rules out a square. Granville [2, §7] asks about eventual existence for every nonperiodic Lucas sequence.

**Why these five indices?** The corresponding cyclotomic factor is quartic in $P^2,C$. On setting $x=C/P^2$, a square gives a rational point on a quartic curve. That curve alone misses a vital piece of information. The denominator of $x$ is square. Keeping this information when factoring over a degree-four field gives an elliptic curve over that field and a rationality requirement on one coordinate. A rank bound of **two** now suffices in the hardest cases because the local vector space has dimension four. We use elliptic Chabauty [3,4]. All finite data can be reconstructed with the accompanying files. No modular or sign result from the project is assumed. There is one published Lucas-sequence input in §2.

# 2. Separating the old primes

Let $\alpha,\beta$ be the roots of $Z^2-PZ-C$ and write $V_n=\alpha^n+\beta^n$ and $A_n=\Phi_n(\alpha,\beta)$ with homogeneous cyclotomic polynomials. We have
$$
 U_n=\prod_{d\mid n,\ d>1}A_d,\qquad
 A_{Lw}=\Phi_L(\alpha^w,\beta^w).
$$
The second identity uses the support of $w$. Thus the parameters at the base index are $P'=V_w>0,\ C'=-(-C)^w$, coprime since $V_w\equiv P^w\bmod C$. The new discriminant is $(\alpha^w-\beta^w)^2>0$, by distinct absolute values. A primitive prime at $L$ for these parameters is primitive at $Lw$ for the original ones. Indeed it is prime to $L$ (its order divides $\ell\pm1$ for a prime $\ell$), so also prime to $Lw$. Its occurrence in $A_{Lw}$ implies exact order $Lw$ for the original root ratio in the residue field, and the entire valuation comes from $A_{Lw}$. The exceptional parameters $P'=2,C'=1$ require odd $w$ and $C=1$, and $V_w\ge4$ for odd $w\ge3$. It suffices to prove the result at the five base indices.

At a prime $\ell$ of $A_L$ the roots are units because $\ell\nmid C$. Reduction of the cyclotomic polynomial shows that the order of their ratio is $L/\ell^{v_\ell(L)}$. If $\ell\nmid L$ this is a primitive divisor with its full valuation. For $\ell\mid L$, the order is one for coincident roots and divides $\ell-1$ or $\ell+1$ otherwise. It follows that only the following possible factors require attention.

* At 15 and 30 only 5 can occur from the index. The two factors are 1 modulo 3 by the coefficient table below, precluding five times a square.
* At 20 only 5 can occur. If $C\equiv2\bmod4$ the desired result is already [2, Theorem 3]. Otherwise $A_{20}\equiv1\bmod8$, by the table and coprimality. This excludes five times a square.
* At 24 only 2 can occur. When $P,C$ are odd, $A_{24}\equiv6\bmod8$, so $A_{24}/2$ is nonsquare. For opposite parities the factor is odd.
* At 16 only 2 can occur. For $P$ odd the factor is odd. For even $P$ it has valuation one.

Write $A_L=P^8 f_L(C/P^2)$. The five coefficient lists, in ascending order, are obtained by expanding the cyclotomic products.

| $L$ | $1$ | $x$ | $x^2$ | $x^3$ | $x^4$ |
|---:|---:|---:|---:|---:|---:|
| 15 | 1 | 9 | 26 | 24 | 1 |
| 16 | 1 | 8 | 20 | 16 | 2 |
| 20 | 1 | 8 | 19 | 12 | 1 |
| 24 | 1 | 8 | 20 | 16 | 1 |
| 30 | 1 | 7 | 14 | 8 | 1 |

**The odd $P$ case at 16.** A square $A_{16}$ gives $v^2=u^4-4u^2+2$ with $u=(P^2+2C)/C$ of absolute value greater than two. Then $(u^2,uv)$ lies on $Y^2=X(X^2-4X+2)$. In ordinary two-isogeny descent [5], the first image is contained in $1,2$ by positivity and support. The dual coefficients are $8,8$, with possible classes $\pm1,\pm2$ and 2 present. Class $-1$ requires a square $-a^4+8a^2b^2-8b^4$ for coprime integers $a,b$, impossible modulo eight for odd $a$ and by valuation three for even $a$. Thus the product of image sizes is four and the rank is zero. Good reduction at 3 has order two, leaving no such point.

We are reduced to a square $A_L$ for $L\ne16$, or $A_{16}/2$ square with $P$ even.

# 3. The denominator gives four square classes

Put $e_L=1$ except $e_{16}=2$. Denote the four roots of $f_L(-Y)$ by $a,b,c,d$ in the real cyclotomic field $K=\mathbb Q(\zeta_L+\zeta_L^{-1})$. By pairing opposite exponents these numbers are $1/(2+\zeta_L^j+\zeta_L^{-j})$ for unit classes modulo sign. In particular all exceed $1/4$. For $L\ne16$ use $c$ as generator. At 16 use $u$ satisfying $u^4-4u^2+2=0$, with $c=u^2+u^3/2$. The generator in each case gives a power basis of the ring of integers.

Write $x=C/P^2>-1/4$. Then
$$
 A_L/e_L=\prod_{\theta\in\{a,b,c,d\}} (C+P^2\theta).
$$
All four factors are totally positive algebraic integers. At 16 use evenness of $P$ and integrality of $2\theta$. In this row each factor is a unit above two. In the other rows every denominator prime of $x$ is absent by coprimality. At any prime not dividing the polynomial discriminant or the leading coefficient the factors have disjoint supports, by separability. Consequently a square forces even valuations there. The remaining data are as follows.

| $L$ | field discriminant | ramified primes with $(e,f)$ |
|---|---:|---|
| 15, 30 | 1125 | $3:(2,2),\ 5:(4,1)$ |
| 16 | 2048 | $2:(4,1)$ |
| 20 | 2000 | $2:(2,2),\ 5:(4,1)$ |
| 24 | 2304 | $2:(4,1),\ 3:(2,2)$ |

There is just one prime above each listed rational prime. At residue degree one the norm valuation equals the ideal valuation. At degree two the reduction of $\theta$ is outside the prime field, since it generates the ring of integers, so the factor cannot vanish. Thus the principal ideal of each factor is square everywhere.

All fields have class number one. Their unit signature dimensions are three, except at 16 where the dimension is four. These small field calculations are certified in the accompanying descent script. By the unit theorem the totally positive unit classes modulo squares number two, or just one at 16. Use $T=1$ and, when present, a second representative
$$
 T=c\quad(L=20,24,30),\qquad T=c/(4c-1)\quad(L=15).
$$
These are totally positive nonsquare units, as checked directly in the fields. Galois conjugation fixes the unique nontrivial totally positive class. We have therefore obtained the simultaneous conditions
$$
               T(x+\theta)\in K^{\times2}\quad\text{for all four }\theta.       \tag{1}
$$
This is where the square denominator is used.

# 4. A rank certificate

For each of the nine choices of $(L,T)$ take
$$
 E:\ Y^2=X(X-r)(X-t),\quad
 r=T(a-b),\quad t=T(a-d),\quad X=T(x+a).
$$
Condition (1) supplies a point on $E(K)$. The choice of the omitted root $c$ is arbitrary up to conjugation. The file `descent.gp` fixes the order of the roots and certifies the following upper bounds.

| $L$ | initial dimensions | after real places | after finite places | rank bound |
|---|---:|---:|---:|---:|
| 15 | 14 | 10 | 3 | 1 |
| 16 | 10 | 6 | 4 | 2 |
| 20 | 12 | 8 | 3 | 1 |
| 24 | 12 | 8 | 3 | 1 |
| 30 | 14 | 10 | 4 | 2 |

Here are the mathematical steps behind the computation.

1. Full two-descent [5,6] injects $E(K)/2E(K)$ into the pair of square classes $([X],[X-r])$. Use $(1,1)$ at infinity and replace a zero factor at a root by the product of the other two factors. Outside primes over two and those in $rt(r-t)$, the three factors have disjoint zero sets and poles of even valuation. With class number one the candidate classes thus have a basis consisting of $-1$, three fundamental units and a generator for each allowed prime ideal.
2. At a real embedding the signs are those on the unbounded component, or those on the interval between the two smallest roots of $0,r,t$. Each real place gives a linear condition over $\mathbb F_2$.
3. At a finite place $v$ the image has dimension two at odd primes, or $2+[K_v:\mathbb Q_2]$ at two. Indeed on a sufficiently small subgroup the formal logarithm identifies doubling with multiplication by two on an additive ideal. The kernel-cokernel sequence for the finite quotient then gives index $4/|2|_v$ with the normalized absolute value. The kernel size four comes from full two-torsion.
4. Take the explicit local pairs supplied in the file, as many as the required dimension. Each comes from an abscissa for which the cubic is a local square. The script tests this, checks linear independence and fails if the required dimension is not reached. Valuation parity and the unit class modulo the prime to exponent $2v(2)+1$ suffice by Hensel. The script imposes membership in each span by multiplying by its left nullspace. Subtract two from the resulting global dimension for the two-torsion.

The class and unit computations use PARI's certification step. No conjectural estimate of the regulator or the rank is used.

# 5. Local computation and uniqueness

Let $p$ be the auxiliary prime in the table below. Work simultaneously at **all** places above it. The ring
$$
 \mathcal O=\mathcal O_K\otimes\mathbb Z_p,\qquad R=\mathcal O/p\mathcal O
$$
is used with its given integral basis. Thus $R$ has dimension four over $\mathbb F_p$ and can be a product of fields. Rational residues are the scalar subspace. These primes are unramified and of good reduction. The values of $M$ below are prime to $p$.

## Computing the available directions

Write $Z=-X/Y$ at infinity and $\omega=dX/(2Y)$. For any point $G$ such that $MG$ reduces to infinity everywhere above $p$, use
$$
                 \lambda(G)=Z(MG)/p\bmod p.
$$
This equals $\log(MG)/p\bmod p$ by the formal logarithm with differential $\omega$. We exhibit as many points as the rank bound with independent vectors. Let $W$ be their $\mathbb F_p$-span in $R$. It follows that whenever a global point $S$ is in the kernel of reduction, its logarithm, after dividing out its largest common power of $p$, reduces into $W$, provided $S\ne O$.

To see this, the logarithms of the displayed multiples are independent over $\mathbb Q_p$, by clearing denominators and reducing a primitive relation. They exhaust the rank, so a nonzero integer multiple of $S$ is an integral combination of these multiples, after killing torsion. Write $\log S$ in this basis over $\mathbb Q_p$. After removing the minimum coefficient valuation, independence modulo $p$ prevents any further cancellation. In particular **no saturation or generator claim** is needed. The same reasoning puts $\lambda(G)$ in $W$ for any other global point for which it is defined, including when the residue vector vanishes.

## Testing a rational coordinate

First suppose $v_p(x)<0$. The equation $X=T(x+a)$ gives a pole at every component and $v_p(x)=-2k$ for some $k>0$. The point reduces to infinity. Since $XZ^2\equiv1$ in each residue field and the logarithm agrees with $Z$ to first order, the nonzero leading direction $v\in W$ must satisfy
$$
                    T v^2\in\mathbb F_p .
$$
In fact $p^{2k}X$ reduces to $T$ times a nonzero scalar. The checker finds no such $v$.

Now fix a finite residue $x=u\bmod p$, with $0\le u<p$. Retain only those with every $T(u+\theta)$ square in $R$. All factors are units in the tested disks. For every possible ordinate $Y\bmod p$ at $X=T(u+a)$, lift it modulo $p^2$ by Hensel. Denote the resulting point, with $x=u$, by $B$. The checker verifies that $MB$ reduces to infinity, and computes $\lambda(B)$ modulo $p$ by division polynomials [6]. It does this for every candidate, so there is no need to assume $M$ annihilates any larger group.

If a rational coordinate $x$ in this disk satisfies $x\equiv u+pj\bmod p^2$, the corresponding global point $S$ must satisfy
$$
       \lambda(S)=\lambda(B)+j\,M T/(2Y)\in W.                    \tag{2}
$$
This follows by differentiating in the local parameter $x-u$. Indeed the first-order differential is $T\,dx/(2Y)$ and multiplication by $M$ multiplies it by $M$. Equivalently, the expansion at the origin of $S-B$ has linear term $T(x-u)/(2Y)$ and higher terms of order at least two. These expansions are integral since $2Y$ is a unit.

In each surviving disk the direction $MT/(2Y)$ is **outside** $W$. Thus if two global points here had distinct rational coordinates, take their difference and apply the leading-direction argument at the actual valuation of the coordinate difference. The leading vector would be a nonzero scalar times $T/(2Y)$, impossible. If the coordinates agree then the matching residue of $Y$ fixes the sign. This proves uniqueness to all orders, a step which checking just the first two digits would not give.

## Data for reproduction

The twist column is 0 for $T=1$ and 1 for the other unit. Counts include choices of sign for the ordinate and use all components above $p$. A listed coordinate means that the actual global point with this coordinate is exhibited in the certificate, not simply that a residue survived.

| $L$ | twist | $p$ | $M$ | disks tested | after (2) | coordinates |
|---:|---:|---:|---:|---:|---:|---|
| 15 | 0 | 7 | 2480 | 10 | 2 | $0$ |
| 15 | 1 | 7 | 2480 | 10 | 2 | $-1/4$ |
| 16 | 0 | 5 | 644 | 4 | 2 | $-1/4$ |
| 20 | 0 | 7 | 2420 | 8 | 2 | $-1/4$ |
| 20 | 1 | 7 | 2420 | 8 | 2 | $0$ |
| 24 | 0 | 5 | 24 | 4 | 2 | $-1/4$ |
| 24 | 1 | 13 | 1584 | 12 | 2 | $0$ |
| 30 | 0 | 7 | 2448 | 10 | 2 | $1/4$ |
| 30 | 1 | 19 | 2688 | 16 | 4 | $0,-1/4$ |

The file `local.py` gives the roots $a,b,c,d$, points and arithmetic in ascending power-basis order. Points in the last column suffice for the directions except that at 16 and at 30 with twist 0 we need one additional point. In the field generators of §3 these are
$$
 (2u^3-7u,-2u^3+4u^2+6u-12),\qquad
 (2c^3-16c^2+27c-7,-3c^3+22c^2-28c+5)
$$
respectively. All points are checked on the curve in exact arithmetic.

For example, at 30 with twist 0 the two directions modulo seven are $(6,2,4,0)$ and $(3,1,6,1)$, in the basis $1,c,c^2,c^3$. Among ten disks just two survive, the two signs at $x=1/4$. The checker constructs the finite ring, squares all its elements, evaluates (2), and matches the full list to the displayed global points. It tests the differential formula again by displacing the input by $p$. The companion PARI script checks the rank bounds separately.

# 6. Conclusion and limits

Since $C\ne0$ and $D>0$, the slopes $0,-1/4$ are excluded. Thus $L=30$ and $C/P^2=1/4$. Coprimality gives $P=2,C=1$. Here $A_{30}=31^2$, a genuine failure. The reduction of §2 completes the theorem.

The proof concerns fixed prime supports and divisibility patterns. It does not give a threshold for unrestricted indices or a conclusion for negative discriminant. Nor does it assert that a primitive prime occurs to exponent one. The finite routines are part of the proposed proof, and both the reasoning and its implementation should be reviewed independently. They are separate from the large diagnostic searches. No end-to-end formal verification or priority claim is intended.

# References

1. Y. Bilu, G. Hanrot and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer numbers*, J. reine angew. Math. **539** (2001), 75–122. [DOI](https://doi.org/10.1515/crll.2001.080).
2. A. Granville, *Primitive prime factors in second-order linear recurrence sequences*, Acta Arith. **155** (2012), [DOI](https://doi.org/10.4064/aa155-4-7). See Theorem 3 and §7 in [the preprint](https://arxiv.org/abs/1212.6306).
3. N. Bruin, *Chabauty methods using elliptic curves*, J. reine angew. Math. **562** (2003), 27–49.
4. A. Bremner and N. Tzanakis, *On squares in Lucas sequences*, [DOI](https://doi.org/10.1016/j.jnt.2006.10.007). This treats squares of whole terms. See also their *Lucas sequences whose $n$th term is a square or an almost square*, [DOI](https://doi.org/10.4064/aa126-3-4).
5. J. H. Silverman and J. Tate, *Rational Points on Elliptic Curves*, 2nd ed., Springer, 2015.
6. J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009, Chapters III, IV, VII and VIII.
7. The PARI Group, *PARI/GP*, version 2.17, [documentation](https://pari.math.u-bordeaux.fr/doc.html).

The underlying research used Astra 6.3 extensively. ChatGPT and Codex assisted with these mathematical extensions, computations, internal checks and writing.
