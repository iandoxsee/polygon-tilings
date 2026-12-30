# A second calculation at indices 40 and 60

This note records an audit of [the seven twists](forty-sixty.md). It uses the same curves, proposed points and local abscissas, with separate arithmetic. The [Python verifier](independent_4060.py) reads only the abscissa table in [forty-sixty.gp](forty-sixty.gp) and does not run GP or import the quartic arithmetic library.

## A three-unit test for the omitted class at 40

This short check avoids the larger case split in [the general binary-prime argument](binary-prime.md). Assume $Q\equiv2\bmod4$ and let $z=\zeta_{40}$, $\xi=z+z^{-1}$, $K=\mathbb Q(\xi)$. In this paragraph use the **original** coefficients and the field of conductor 40. Put
$$
 A=P^2-2Q-Q\xi,\qquad D=5-2\xi.
$$
At a failure all valuations of $A$ at odd primes are even. Indeed its norm is the homogeneous factor at 40, and the residue of $\xi$ at a prime dividing $A$ is uniquely determined in the prime field. The norms and order argument are as in §1 of the main note. At two, $A/D\equiv1\bmod4$ since $Q\equiv2\bmod4$ and $P$ is odd.

Now $D=(2-z)(2-z^{-1})$ has norm $\Phi_{40}(2)=61681$, a prime. Pair $A/D$ with the real cyclotomic unit
$$
 E_r(z)=z^{(1-r)/2}\frac{1-z^r}{1-z},\qquad r=3,7,9.
$$
The unit property follows since $r$ is prime to 40 and $1-z^r$ and $1-z$ are conjugate units. Quadratic Hilbert reciprocity gives a trivial contribution from each dyadic place, because the quadratic extension for a unit congruent to one modulo four is split or unramified. At odd places only the prime of $D$ contributes. Its bit is the quadratic character of $E_r(2)$, since one can take $z=2$ at a prime of the full field over it, and $E_r(z)=E_r(z^{-1})$.

The eight embeddings in increasing order of $j$ have indices
$$
    J=(1,3,7,9,11,13,17,19).
$$
The negative signs of $A$ form a prefix of length $k$, possibly empty, when $Q>0$ because the cosine decreases. If $Q<0$, all signs are positive since $A=P^2-Q(2+\xi)$ and $2+\xi>0$ at every embedding. The signs of $D$ are all positive. The real product therefore equals $(-1)^{\sum_{i=1}^k\lfloor rJ_i/40\rfloor}$, by the sine quotient for $E_r$. The following table lists the cumulative survivors.

| $r$ | Character at 61681 | Remaining prefix lengths |
|---|---|---|
| 3 | $+1$ | $0,1,2,3,4,5,6,8$ |
| 7 | $-1$ | $3,5,6$ |
| 9 | $+1$ | none |

This contradiction disposes of $Q\equiv2\bmod4$ at 40 for both root types.

## Checking the unit classes and the finite images

Return to the notation $L,c,a,b,d$ of the main note. Each quartic field is generated integrally by $c$, since its inverse differs from the standard integral generator of the real cyclotomic field by two, and $c$ is a unit. The Minkowski bound is less than five in both fields. The script checks that neither quartic has a linear factor modulo three. At two the quartic for $L=20$ has one doubled irreducible quadratic factor, and that for $L=30$ is irreducible. Thus only the norm-four prime for $L=20$ is needed to prove class number one. A generator of that prime is in the table below.

For an independent unit basis, test every nonempty product of $-1,c,c-1,b-1$ by its signs and its square class modulo eight. Each such product fails at least one test. This proves independence, and the unit theorem gives dimension four. For $T=c$ the constancy of the class under conjugation can also be seen by writing $\zeta_L=w^2$. The ratio of conjugates $c/\theta$ is
$$
 \left(\frac{w^j+w^{-j}}{w+w^{-1}}\right)^2
$$
for an odd $j$. The quotient is a polynomial in $(w+w^{-1})^2$ by the recurrence for $w^j+w^{-j}$, so it lies in the real field of conductor $L$.

The local calculations use the following prime generators, written in ascending powers of $c$. The script verifies their norms and reduction at the indicated residue polynomial $g$.

| $L$ | Prime | $g$ | Generator |
|---|---|---|---|
| 20 | 2 | $x^2+x+1$ | $(-35,155,-117,10)$ |
| 20 | 5 | $x+2$ | $(-6,19,-12,1)$ |
| 30 | 3 | $x^2+2x+2$ | $(-15,55,-38,5)$ |
| 30 | 5 | $x+3$ | $(-4,14,-8,1)$ |
| 30 | 2 | $x^4+x+1$ | $2$ |

We separate valuation parity by exact division by the indicated generator. At odd primes units are compared modulo squares in the residue field. At two with ramification index $e$, unit square classes are determined modulo the prime to power $2e+1$ by Hensel's lemma. At $L=30$ this means reduction modulo eight. At $L=20$ this means modulo $4\mathfrak p$ for the unique prime $\mathfrak p$ above two. Record the four coefficients modulo four and the remaining difference divided by four modulo $\mathfrak p$. In both cases squares of representatives with coefficients in $\{0,1,2,3\}$ give all square residues.

For each curve the script directly enumerates the candidate pairs of global classes. It tests the real places by rational intervals enclosing all four conjugates, using the actual order of the three roots of each cubic. It tests the local abscissas by checking that their cubic values are nonzero squares and enumerating all subset products of the pairs of local images. The resulting $64$ classes at two and four classes at each odd prime are distinct and exhaust the local image by the formal group index used in the main proof. The counts of global pairs after these tests agree with the dimensions in the main note.

## Checking every coordinate lift

The local check uses Jacobian coordinates $X/Z^2,Y/Z^3$ in place of division polynomials. At the prime 19 the quartic splits into two irreducible quadratic factors, so the verifier constructs idempotents for the two components and lifts them modulo $19^2$ by $e\mapsto3e^2-2e^3$. It works in the components separately and adds the projected formal parameters. The other auxiliary primes are inert in their respective fields.

For each point and component, compute the order $k$ of the reduction by testing divisors of the stated multiplier $M$. Compute $k$ times the lifted point modulo $p^2$ by doubling and mixed addition, retaining projective coordinates even at the last operation. The verifier requires that the result reduce to infinity and that $Y$ be a unit in the component. The formal parameter there is $-XZ/Y$. Multiplication of that parameter by $M/k$ gives the desired logarithm modulo $p^2$, since the formal group law agrees with addition to first order.

The computation repeats this for every rational next digit $j=0,\ldots,p-1$ in all 90 initial discs and tests the differential formula at every lift. It gives exactly the logarithm spaces and surviving residues of the main calculation. In particular no extra mixed-sign ordinate survives at 19. The passage to actual global uniqueness uses the same leading-direction argument as in [the audit at 32](independent-32.md). It does not assume saturation.

Run in the sieve directory with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B independent_4060.py
~~~

This is a second computation inside a paper proof. It shares the descent and formal group theorems of the main proof. It has no Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the calculations and checks.
