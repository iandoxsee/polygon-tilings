# Independent checks of the arguments at 28, 36 and 48

The two height arguments need more than pointwise convergence. After subtraction and division by five, the calculation of roots uses coefficientwise divisibility in the residue-disc parameter. Here is one way to check the precision and the signs of the corrections in [the calculation at 28](twenty-eight.md) and [the one at 36](thirty-six.md).

## Why the truncation works for a whole disc

Work in the ring $A=\mathbb Z_5\langle j\rangle$ of restricted power series, with its coefficientwise 5-adic valuation. On each disc the radicand of the square root has constant reduction 1. The branch reducing to 1 exists in $A$ by Hensel's lemma, or by expanding the square root about 1. The two displayed projective vectors for the elliptic $x$-coordinates reduce to fixed primitive vectors. They also do so at infinity, using $z=1/t$ and $w=yz^3$. In particular the first curve near infinity has formal parameter $-z(1-2z^2)/w$.

Let $k=\#E(\mathbb F_5)$ and $F_m=(\phi_m,\psi_m^2)$ on the projective $x$-line. In all four cases $5\nmid k$. The map $[k]$ sends the fixed reduced point to the identity, so the formal parameter is in $5A$. The term linear in the parameter under $[5]$ has coefficient five, and the higher terms have integral coefficients. Hence after another $i$ multiplications by five the parameter lies in $5^{1+i}A$. The vector $(X_i,Z_i)=F_{k5^i}(v)$ has $X_i$ a unit in $A$ by good reduction, and $Z_i/X_i\in 5^{2+2i}A$ by the double pole of $x$ at the identity.

Write $L_i=-\log(X_i)/(2k^2 5^{2i})$, taking the logarithm on a series with constant nonzero reduction by extracting its constant root of unity. Homogeneity and composition give
$$
 L_{i+1}-L_i=-\frac{\log\phi_5(1,Z_i/X_i)}{2k^2\,5^{2i+2}}
       \in 5^{2+2i}A.
$$
Here the missing linear term of $\phi_5(1,Z)$ is essential. This shows $L-L_0\in25A$. It justifies truncating before dividing by five and reducing the resulting equation, even for the double root at infinity. For that root one also uses the exact vanishing constant and evenness before removing $j^2$.

## Why the height corrections have a plus sign

If $F_m(v)=d v'$ with $d$ a positive integer and $v'$ primitive, then $L(v')=m^2 L(v)+(\log d)/2$. On the other hand $c_p(v')=m^2 c_p(v)-v_p(d)/2$. Good reduction prevents any good prime from dividing $d$. Thus $L+\sum c_p\log p$ scales by $m^2$. The $c_p$ are initially real limits. For each point under discussion the duplication pattern gives a rational number, and the multiplication and scaling identities then give rational values at all multiples used to clear indices and torsion.

For a primitive vector the correction contributed by a common exponent two at the first doubling only is $1/4$. If that exponent recurs at every doubling the correction is $1/3$. At 28 the two patterns at two are respectively repeated for the first curve when the input numerator $A$ is even, and once for the second when $A,B$ are odd. At 36 they are once for the first curve when $A,B$ are odd, and repeated for the second when $B$ is even. At seven or three respectively only the second curve contributes, with the repeating pattern. This gives the stated tables, including the infinity points represented by $(A,B)=(1,0)$.

## Independent computations

Run the following in the sieve directory with PARI/GP 2.17 and the Lean project toolchain.

~~~sh
gp -fq cross_heights.gp
gp -fq cross48.gp
bash verify_twist_residues.sh
bash verify_shared48.sh
~~~

* [The height replay](cross_heights.gp) evaluates the homogeneous maps with PARI's division polynomials, preserving the scale of each vector. It compares four successive height refinements against the predicted precisions, and tests $h(mG)=m^2h(G)$ modulo $5^{10}$ for $1\le m\le12$ on each curve. At the bad primes the script checks eight doublings and extrapolates the tail by the pattern proved on paper. It checks 25 inputs on each of six discs using the elliptic logarithm directly. The 11 and 10 candidate rows agree with the Python calculations. The three surviving classes for each index have the predicted valuations at the nonzero multiples of five tested.
* At 28 the same script independently checks saturation and sifts all free coefficients modulo 180 and 630. Only the relations between the two reduced $x$-coordinates are required. Each surviving center has exactly one lift modulo this pair of moduli. See the [output](cross-heights.txt) and the [corresponding sieve at 36](cross_thirty_six.gp). The separate [descent at 36](descent36.md) also removes the dependence of the rank calculation on PARI.
* At 48 [the replay](cross48.gp) checks the ranks and torsion of both unshifted models, the two reference fractions, denominator and numerator tests through multiplier 40, and equality of the actual primitive pairs with both homogeneous multiplication polynomials through multiplier 13. See the [output](cross48.txt).
* [TwistResidues.lean](TwistResidues.lean) proves the modulo-four contradictions in both cubic fields from the integral equations, cubic relations and independence of the three basis elements. [Shared48.lean](Shared48.lean) proves the local denominator and numerator updates from the shapes of the homogeneous multiplication formulas. It rules out a common coordinate with denominator $v^2$, $6\mid v$, assuming that on each curve it meets the corresponding reference point through finite chains of these updates. The passage from elliptic points to such chains uses primitivity, the rank bound and clearing torsion on paper. The two [twist](twist-residues-lean.txt) and [shared-coordinate](shared48-lean.txt) logs show the axioms used.

The finite tests do not prove convergence, rank, or completeness of the curves' rational points. The cited arguments remain research drafts. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematical review and verification.
