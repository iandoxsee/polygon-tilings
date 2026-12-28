---
title: "Odd multiplicity after doubling the index"
subtitle: "An extension to both signs of the second Lucas parameter"
author: "Ian Doxsee"
geometry: margin=0.92in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. Statement

Let $P>0$ and $C\ne0$ be coprime integers with $D=P^2+4C>0$. Put $U_0=0,U_1=1$ and $U_{j+2}=P U_{j+1}+C U_j$, so $Q=-C$ in standard notation.

**Proposed theorem.** At each of the following indices $U_N$ has a prime divisor of odd exponent which divides neither $D$ nor any earlier positive-index term. All exponents $i,j,k$ below are arbitrary nonnegative integers.

$$
\begin{array}{lll}
 28\cdot2^i7^j,&32\cdot2^i,&36\cdot2^i3^j,\\
 40\cdot2^i5^j,&48\cdot2^i3^j,&60\cdot2^i3^j5^k .
\end{array}
$$

For example, the last entry covers all multiples of 60 supported on $2,3,5$. At the undoubled index 30 the Pell sequence already gives a counterexample to an unrestricted assertion.

This is a research draft for independent review. We use §§2–7 of the companion *Odd multiplicity in nine families of Lucas cyclotomic factors* (N) for notation, standard descent and the local argument. N §7 proves the powers of two row directly. The other rows are proved here, with no dependency on the longer sign arguments. The method is elliptic Chabauty in the sense of Bruin [N, reference 2].

# 2. Why doubling allows both signs

Put $N=Lw$, with $L=14,18,20,24,30$ respectively and $w$ even, supported on primes of $L$. Write $\alpha,\beta$ for the roots, $V_w=\alpha^w+\beta^w$. Now
$$
 z=V_w/|C|^{w/2}>2,\qquad \alpha^w\beta^w=C^w>0.
$$
The strict inequality follows because the two positive powers are distinct. Thus the square-class test uses a rational input even when $|C|$ is not square. Set $D_L=\varphi(L)/2$. With the polynomials of N §2 we get
$$
 A_N/|C|^{wD_L}=(-1)^{D_L} F_L(-z^2).
$$
This follows by homogeneity in the squared sum and product. The scaling exponent is even.

The order test in N §2 excludes old or discriminant primes with the following qualifications. At 14 and 18 the odd candidate $q=7$ or 3 would require $z\equiv0\bmod q$, since the polynomial reduces to $z^6$ there and the denominator uses only primes of $C$. For $q\mid z$ the right side is $-q\bmod q^2$, ruling out $q$ times a square. At 20, 24 and 30 the required prime-to-$q$ part is already too large for $q\pm1$. At 2 only odd part three of $N$ needs attention, since the roots have ratio of order at most three in characteristic two. The relevant row is 24. Here $F_{24}(-z^2)$ homogenized in lowest terms is odd for opposite parities and 6 modulo 8 for odd numerator and denominator. Removing the factor 2 in the latter case leaves a nonsquare. It suffices in every row to exclude
$$
 y^2=(-1)^{D_L} F_L(-z^2),\qquad z>2.
$$

Use the entries $K,b,c,r,t$ of N §§4–5 with their original signs. The norm factorization there now gives
$$
 v^2=z^4-bz^2+c^2,\qquad X=-b+2z^2+2v,\quad Y=2zX,
 \qquad E:\ Y^2=X(X+r)(X+t).
$$
For the cubic rows take conjugate factors $z^2-A$ with $A=4-h^2$ as in N. For the quadratic rows use the conjugates of the displayed quartic. The conjugates are positive since $z>2$ and all the roots in $z^2$ of the original paired cyclotomic polynomial lie strictly between 0 and 4 after the sign change. The coprimality argument in N §4 is unchanged by substituting $-z^2$ in place of $z^2$. Both $X$ choices are totally positive since their product is $rt>0$ and their sum is $4z^2-2b>0$ at each embedding. The inverse coordinate and its derivative are still $\psi=Y/(2X)$ and $d\psi/\omega=2v$.

# 3. The three calculations over quadratic fields

We bound the rank over $K$ by one, or equivalently the full two-descent image by eight. Write $[u]$ for the class of $u$ modulo squares, and use the coordinate conventions of N §5. In the two real embeddings, in the order of positive then negative square root, $r>t$ at the first and $r<t$ at the second. For $B=X+t$ its sign is the sign of $X$ at the first embedding and positive at the second. For $B=X+r$ the roles reverse. This follows by locating $X$ between the two negative roots if $X<0$. At roots use the nonzero replacement in the descent map, giving the same sign rule.

**20 and 24.** Take $B=X+t$. In either field $[B]$ is supported at the single prime over two. Its two signs and valuation parity there determine it. The signs follow from $[X]$. At 20 use the prime over 5 and at 24 use the prime over 3. There $r$ has valuation one and $t$ is a unit with nonsquare residue. If $v(X)\le0$ then $(X+r)/X$ is a local square and $B$ is locally square. If $v(X)>0$ then $B$ reduces to $t$, and $v(X)>1$ forces $v(X)$ odd by the equation. Thus the residue character of $B$ follows from $[X]$, also at the two-torsion points by direct substitution. Changing $[B]$ by the totally positive generator at two changes this character. At 20 that generator is 2, and at 24 it is $2-d$ of norm 2, where $d=\sqrt2$. Consequently $[X]$ determines $[B]$.

The class $[X]$ is supported on two primes, those of $rt$. We show that its two real signs coincide, giving at most eight choices. At the prime above two both $r,t$ have valuation one. Translate by $(-t,0)$ to make $v(X)$ even if necessary. This changes both real signs together. For $v(X)\le0$ the class of $X$ is represented by $(1+r/X)(1+t/X)$. For $v(X)\ge2$ the class of $X/(rt)$ is represented by $(1+X/r)(1+X/t)$. In both cases the representative is 1 modulo four at 20, or 1 modulo two at 24, by the table of $r,t$. At 20 a class with even valuation at two has representatives
$$
 \pm\phi^j(2+\phi)^k,\qquad j,k\in\{0,1\}.
$$
The unit squares modulo four are $1,1+\phi,2+3\phi$, and $2+\phi$ is the negative of the last modulo four. Hence the required congruence forces $j=0$. At 24 the representatives are $\pm(1+d)^j3^k$. Unit squares are 1 modulo two, forcing $j=0$ again. Since $rt$ is totally positive this proves the assertion. For $X=0,-r,-t$ the sign conclusion is immediate.

**30.** Use $B=X+r$ and translate by two-torsion so that $[X]$ has even valuations at both the prime above 3 and the prime above 5. This is possible since $r=3\phi^2,t=3-\phi$ generate independent classes at those primes. Thus $[X]$ is a unit class $\pm\phi^j$. At either prime positive valuation of $X$ is impossible since one difference has valuation one and the other valuation zero. At 3 this makes $[B]=[X]$ locally, and at 5 it makes $B$ locally square. As $B$ is supported up to squares only at 2 and 3, and positive at the first embedding, it has class $\phi^l 2^k$ with $l,k\in\{0,1\}$. The test at 3 gives $l=j$ since $\phi$ has nonsquare norm there. The test at 5 gives $k=l$ since $\phi,2$ both reduce to nonsquares. Finally $B$ has the sign of $X$ at the second embedding, so $[X]=[\phi^j]$ with positive first sign. Only two possibilities remain after translation. The rank bound follows. Moreover every point with totally positive $X$ is a double or a double plus $(0,0)$. Indeed $j=1$ gives mixed signs even after undoing the translation, whereas $j=0$ gives a trivial normalized pair. Of the two-torsion points only infinity and $(0,0)$ have totally positive first class.

# 4. The two cubic fields calculations

At 14 and 18 use $K_7$ and $K_9$ with $h,k=h^2-2,A=4-h^2$ as in N. Here $r=A(1+h)^2,t=A(1-h)^2$. Take $B=X+r$. The global candidates for $[X]$ are products of subsets of $-1,h,k,A$. For $[B]$ also allow 2. Here are exact tests cutting the $16\cdot32$ candidates down to eight.

1. At each embedding $B$ is positive when $r>t$, and has the sign of $X$ otherwise. This leaves 64 pairs.
2. At the odd prime of $A$, the local image is generated by the classes of $(0,0)$ and $(-r,0)$. These are $(1,[A])$ and $([-A],[r(r-t)])$. They are independent by the valuations of their entries and the local image has size four. This leaves 16 pairs.
3. At the unique prime over two the local image has size 32. Five independent generators are obtained by taking the following **abscissas** of local points. Retain only the candidates in their span. Eight pairs remain in each row.

| $L$ | five abscissas |
|---|---|
| 14 | $h^2,\ h-1,\ -3,\ h-2,\ (h-2)/4$ |
| 18 | $h^2/4,\ -3,\ -3h^2,\ 1-h+h^2,\ -2+h-2h^2$ |

Here are details for reproducing the finite tests. For a local field $F$ with full two-torsion, $|E(F)/2E(F)|=4\,|2|_F^{-1}$ using the normalized absolute value. Indeed a sufficiently small subgroup is isomorphic by the formal logarithm to an additive ideal. Its doubling index is $|2|_F^{-1}$. In passing to the full group the finite quotient contributes the order of the kernel of doubling on $E(F)$ by the kernel-cokernel exact sequence. At the odd prime the class of a field element is detected by that of its rational norm in $\mathbb Q_7$ or $\mathbb Q_3$ since the extension is totally ramified of odd degree. At two check parity of valuation and the unit part up to a unit square modulo 8, which suffices by Hensel. Thus one can verify that each listed abscissa gives a point simply by testing whether the cubic is a local square. The accompanying checker tests independence and performs all intersections. No bound on generators or on the heights of rational points is being assumed.

# 5. Local uniqueness and the two extra checks

We spell out the data for the local argument of N §6. The points $G=(X,4X)$ are lifts at $z=2$. Let $\lambda=Z(mG)/p$ reduced modulo $p$ with $Z=-X/Y$. The primes are inert and good. Put $s=\sqrt5$.

| $L$ | $X$ at $G$ | $v$ at $G$ | $(p,m)$ | $\lambda$ |
|---|---|---|---|---|
| 14 | $5-h-2h^2$ | $hk$ | $(3,8)$ | $2h^2+h$ |
| 18 | $h+2$ | $hk$ | $(5,27)$ | $4$ |
| 20 | $3-s$ | $-\phi$ | $(3,3)$ | $s$ |
| 24 | $6-3d$ | $1-d$ | $(5,14)$ | $4+3d$ |
| 30 | $(15-3s)/2$ | $(3-s)/2$ | $(7,30)$ | $6+s$ |

Every entry has $\lambda v\notin\mathbb F_p$. Thus the two signs of $z=2$ and the two signs of $v$ exhaust the rational-coordinate lifts of those residues. At 20 and 24 this also holds at $z=0,v=\pm c$, since $\lambda c$ is outside the prime field. The rational square tests at 14, 20 and 24 leave just these residues. A pole is impossible except possibly at 18 by the same argument at infinity as in N §6. At 18 the next digit is
$$
 Z(27G)/5\equiv4+10h+10h^2\pmod{25}.
$$
This excludes a pole as well.

**18, the extra residues $z=\pm1\bmod5$.** The possible finite residues are $\pm1,\pm2$. At the first pair we have
$$
 \psi(12G)\equiv4+5h\bmod25,\qquad
 v(12G)\equiv4h^2+h+4\bmod5 .
$$
Allowing negation and the involution changing $v$ to $-v$ covers both signs of $z$ and both simple roots for $v$ modulo 5. Thus any hypothetical lift can be compared to $12G$ after those operations. A difference from it in the kernel of reduction has leading direction $\lambda=4$. Modulo 25 the possible $\psi$ are therefore
$$
 4+5h+5j(4h^2+h+4),\quad j\in\mathbb F_5 ,
$$
absorbing the nonzero scalar $2\lambda$ into $j$. The $h^2$ coefficient forces $j=0$, leaving the nonzero $h$ coefficient. None is rational.

**30, using total positivity.** Over $\mathbb F_{49}$ at 7 the group has order 60, $G$ has order 30, and $15G=(0,0)$. Full two-torsion gives exactly 15 doubles, all in $\langle G\rangle$. By §3 the reduction of our point must therefore lie in $\langle G\rangle$. In this group the only multiples with finite $\psi$ in $\mathbb F_7$ are
$$
 j=1,14,16,29\pmod{30},
 \qquad \psi(jG)=2,2,-2,-2
$$
respectively. Infinity and $(0,0)$ are poles of $\psi$, already excluded. This leaves only the residues handled at the start of the section.

All possible lifts now have $|z|\le2$, contradicting §2. This proves the proposed extension, subject to checking the arguments and the small tables. It does not settle unrestricted odd indices, nor does it cover complex roots.

# Review notes

For a first pass check the change of sign in §2, the signs of the second descent coordinate in §3 and the comparison modulo 25 in §5. All three are sensitive to the choice of model. The file `doubled.py` reproduces the finite calculations using the arithmetic in `check.py`. For standard sources on elliptic Chabauty, descent and formal groups see N, references 2–4. The project used Astra 6.3 extensively, with ChatGPT and Codex assistance in deriving and checking these extensions and preparing the text. No claim of priority or formal verification is made.
