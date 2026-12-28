# Independent review of the even-index draft

*AI-assisted adversarial review of a working draft. Line numbers and file names refer to the draft before corrections. This is not external peer review.*

I found a false local assertion in the pure-power case, with a direct repair. I found no blocking issue with the $b\ge3$, $d>1$ path or eta calculation. This review assumes the hypotheses of even/all-odd.md, including $4\mid P$, $H$ odd, $(P,H)=1$, $P>2|H|$, and the proof of the odd-level obstruction invoked at $b=2$.

## A counterexample to the proposed dyadic substitution

Write $a=B/\pi$, $v_\pi(2)=e$, $v_\pi(1-a)\ge 2e-1$. The draft claims $2z+(1-a)z^2=y$ can be solved with $z\in\pi\mathcal O$ for every test pair $1+y$. That condition forces $v_\pi(y)\ge e+1$ and can fail. At $m=16$ we have $e=4$. Take $E=1+\pi$ and its conjugate $1+\pi^3-3\pi$ via $\zeta\mapsto\zeta^3$. Their product minus one is $\pi^4+\pi^3-3\pi^2-2\pi$, of valuation exactly two.

**Repair.** For $y=0$ the norm claim holds. Otherwise set $z=(y/2)t$ and solve
$$
 t+((1-a)y/4)t^2=1.
$$
The quadratic coefficient has valuation at least $(2e-1)+2-2e=1$. There is a simple root modulo $\pi$ at 1, hence a root in the valuation ring by Hensel. Thus $1+y$ is the norm of $1+z+z\sqrt a$. The norm criterion only requires that $z$ lie in the local field. If $a$ is already a square the Hilbert symbol is trivial as well. This fixes the proof for all the required pair products.

The parity count for $E$ is correct. At $m=12k+4$, $k$ is odd and the number of negative embeddings is $k$. At $m=12k+8$, $k$ is even and that number is $k+1$. The invertibility in the binary group algebra follows as stated. The upper quarter is nonempty and proper when $m\ge16$.

## Floor comparison

* The only odd-prime failure of $\xi$ being a unit occurs for $M=4p^a$ (among levels with odd part greater than one). Here the reduced root has order four. The test with $u\equiv1\pmod8$ has residue one because $x$ is odd. For $e>4$ the two endpoints at the reduced level are nonunits, and reflection after dropping whole periods works for floor differences on odd inputs. Removing multiples of $q$ makes the two reduced sums agree by $q\equiv\pm1\pmod e$. Thus no extra Legendre term remains.
* At $b=2$, the difference in the two formulas for the increment of the floor sum and $B_d(1,x)$ is
$$
 -(d+1)\sum_i\Delta r_i/(2d)+(d+1)\sum_i i\Delta r_i/d.
$$
This is even in $\mathbb Z_{(2)}$ as the absolute-value multiset is fixed. The difference of its initial linear $x$-terms likewise vanishes since the lifts are equal modulo eight. Simultaneous doubling gives the stated negative swap exactly. For $d=9$ the upper-quarter unit set is just $\{4\}$, so $x=1,-1$ contradict the odd floor law. The $M=12$ and $M=8$ residue exclusions work as stated.

## Paths with $b\ge3$ and $d>1$

* The three sawtooth sums give the weighted levels because all two or four lifts of a unit remain units and the first coordinate is odd. On $0<t<1/2$, $t\ne1/4$, the combination $2A(t)-3A(2t)+A(4t)$ equals $-[t>1/4]$. Pairing the opposite unit representatives therefore produces the displayed $\Omega/2$. The sum of the upper-quarter unit fractions is $3\cdot2^{b-6}\varphi(d)$, including $b=3$. Dividing the unnormalized moving-factor identity by the common level preserves the negative sign. The adjusted $x$ has gcd with $d$ determined by $(ce,d)$, unchanged by $h$.
* At the denominator shear, $x'-x\equiv r(2d)\sigma/(ee')$ modulo $2^b$. The ignored multiple of $2^bR$ is even. The only half-integral case is $b=3$, $d=p\equiv3\pmod4$. There $\mu(r)r\equiv1\pmod4$ and $ee'\equiv1+2a'\pmod4$. Consequently the signed increments alternate between opposite half-integers modulo two. Their sum vanishes on an even path. When $2dR$ is integral the increments instead have one constant parity, which also sums to zero.
* For a single level $N$, the cotangent transform gives the three-term difference for $D_N/N$ equal to $1/4-\sum_{x=c,e,c+e}(x,N)^2/(12N)$. At nonzero frequencies the only singular cases are disjoint by primitivity. Their corrections are the three cosecant-square sums. The constant disappears by $\sum w_N=0$, including the possible $N=1$ term. Signed triangle insertion changes each of the three relevant vertex coefficients by the determinant sign, cancelling the edge change exactly. A backtrack has zero middle coefficient, and the two copies of its endpoint split the old coefficient. This also works at a coincident pair of start and end vertices with different virtual neighbors. The maximal-denominator argument reduces loops to edges among integers and infinity.
* Dividing equation (10) of the base paper by $12N$ and summing gives the edge cost before vertex corrections equal to
$$
 \sum_Nw_N s(a,L/N)-W s(a,L)+W(\ell-1)/4
 +\sum_{i=1}^{\ell-1} b_i(C(c_i)-W/12).
$$
Both endpoints have correction $W/12$. Their inclusion leaves the claimed bracket, with both endpoint $b_i$ included. For $c_j>0$ with adjacent determinants one, $a_j^{-1}\equiv-c_{j-1}\equiv c_{j+1}\pmod{c_j}$. Reciprocity and $a_jc_{j+1}-a_{j+1}c_j=1$ give $R_{j+1}-R_j=b_j-3$ with the stated sign. In particular the resulting cost is $-\sum w_N\Phi(\gamma_N)/12$. For negative $L$ the matrix $-\gamma$ acts identically and changes only representative signs at the terminal vertex and its virtual neighbor. At a translation the zero-edge coefficient is $B$, giving $-WB/12$.
* The construction using $u=(0,1)$ has zero endpoint vertex coefficients, and its two outer edges contribute zero because one denominator is divisible by the full level. The middle path has odd denominators, giving zero vertex corrections. Its length is even since adjacent numerators have opposite parity and both endpoints have even numerators. The shear fixes $u$ and normalizes $\Gamma(m)$, and only the middle path is sheared. This proves the claimed cost congruence modulo four.

## Eta quotient and coefficient obstruction

The canonical logarithmic eta transformation with positive lower-left entry has the same half-logarithm for all $N$, so $\sum w_N=0$ cancels it exactly. Translation and negative lower-left entries agree with the two cost conventions above. The log change is $-\pi i$ times the cost. Thus the square root of the transformed ratio is invariant under $\Gamma(m)$ if the cost congruence holds. Taking the 48th power gives a meromorphic quotient of weight-balanced discriminant products. Invariance makes the original function single-valued in each punctured cusp disk, and the finite pole bound for the power implies a finite pole bound for the function itself.

For $t=2d$, $g=(N,t)$ choose $\rho=\left(\begin{smallmatrix}N/g&j\\t/g&k\end{smallmatrix}\right)$ of determinant one. Then
$$
 \rho^{-1}\begin{pmatrix}N&0\\t&1\end{pmatrix}
 =\begin{pmatrix}g&-j\\0&N/g\end{pmatrix}.
$$
The transformed argument is $(g^2/N)z-jg/N$, with multiplier proportional to $((g/N)(tz+1))^{1/2}$. Only the common factor depending on $z$ needs cancellation, and the remaining constants are algebraic. If $N\mid t$, the shift is integral and the normalized factors cancel. Otherwise $N=Av$ with $A\ge4$, $g=2v$. The transformed rate $4v/A$ has integral exponent in the parameter $e^{2\pi iz/m}$. Among the odd weights the unique least uncancelled rate is $4/2^{b-1}$ at $v=1$, with exponent $-5\mu(d)$. In particular when $b=3$ the apparent competitor $N=1$ cancels. The normalized square has a first nonzero coefficient after its constant term equal to an odd integer times a root of unity.

For bounded denominators one may apply the integral-basis argument of Appendix A over a common number field, since all shifts are roots of unity and taking the normalized formal square root with constant one stays in that field. The leading monomial and algebraic scalar are harmless. The even-weight factors and their inverses have integral coefficients. Over a discrete valuation ring above two, bounded denominators and an integral square imply integrality of the series by minimal scaling. Its first nonzero nonconstant coefficient then doubles in the square, an impossibility here. No assumption of an unramified prime over two is needed.

I have treated the cited eta transformation and integral-basis theorem as standard inputs. This is a mathematical review, not a formal verification or priority assessment.

## Arithmetic stress tests

Using the draft's direct edge sums and a separate translation/inversion recurrence for the eta integers I checked 520 matrix/shear pairs at 20 levels between 24 and 840. Those first matrices were words in the level translations and lower shears, and all 520 had zero cost change modulo four. Thus those tests alone do not exercise the desired obstruction.

Taking $a=m+1$, $L=my$ with $y$ varied, $B=-m((mL)^{-1}\bmod a)$, $D=(1+BL)/a$, I found a nonzero difference modulo four at each of the same 20 levels. Here are examples with both the signed odd-path sum and the Dedekind formula evaluated exactly using the draft's routines.

| $m$ | $(a,B,L,D)$ | Original cost | Sheared cost |
|---|---|---:|---:|
|24|$(25,-432,168,-2903)$|6|12|
|48|$(49,-480,240,-2351)$|12|−2|
|120|$(121,-3240,1080,-28919)$|54|52|
|240|$(241,-16560,1680,-115439)$|274|4|

These are counterexamples to the hypothetical congruence forced by failure. They agree with the proposed obstruction and are independent of the use of bounded denominators.
