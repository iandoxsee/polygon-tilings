# A coefficient-independent test at individual indices

**Update.** [Seven fractions](seven.md) remove the prime exceptional set from 29 onward in a new proof draft. See also the [fixed-multiple extension](multiples.md). Section 1 below records the earlier arithmetic reduction. The [comparison lemma](comparison.md) gives the derivation used for the two new results.

**Proposed theorem for independent review.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$, $P^2<4Q$ and nontorsion ratio of the roots of $X^2-PX+Q$. In the Lucas sequence $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$, a witness at $n$ is a prime outside $P^2-4Q$ first appearing at $n$ with odd exponent.

* For every odd $25\le m\le200001$, **both $m$ and $2m$ have witnesses, simultaneously for all such coefficients**. This is a finite, computer-assisted claim with no bound on coefficient height.
* Among primes $p\le X$, the number admitting **any** such coefficients failing at $p$ or $2p$ is
$$
 \ll X\exp\left(-c\log X/(\log\log X)^{100}\right)
$$
for some absolute $c>0$. In particular the same density-one set of primes works for all coefficients in this family. This assertion allows infinitely many exceptions.

**Stronger bound from internal review.** The [large-sieve refinement](assessment.md#stronger-consequence-of-the-same-hypotheses) gives $X^{1/2+o(1)}$ as an upper bound for the number of such primes. It uses the uniform estimate of §3, replacing the last counting step. This improvement is a separate written argument.

The special role of $Q\equiv2\bmod4$ is the Jacobi correction in [the prime sieve](prime-sieve.md). Here it makes the constraints stronger. It is the same at all heights. We can allow every possible position of the moving endpoint, even an endpoint chosen after seeing the index.

## 1. A condition on one index

Let $m\ge5$ be odd and $n=m$ or $2m$. Use the field and norm argument of [§1 of the prime sieve](prime-sieve.md) directly at $m$, without any size hypotheses on its largest prime. Put $\xi=\zeta_m+\zeta_m^{-1}$ and
$$
 B=P^2-2Q\mp Q\xi,\qquad R=5-2\xi,
$$
using the minus sign for $n=m$. Both are units at two and $B\equiv R\bmod4$. Let $j$ run through the positive integers below $m/2$ coprime to $m$, in increasing order. The negative embeddings of $B$ form a prefix for $m$, a suffix for $2m$, because cosine decreases on this half-circle. The reference $R$ is positive.

Take any positive odd $r$ coprime to $m$, and use the unit $E_r$ of the prime sieve. Define the bit $J_m(r)$ by
$$
 (-1)^{J_m(r)}=\left(\frac{2^r-1}{\Phi_m(2)}\right).
$$
This is the odd reference symbol for **every** such $r$. Indeed $\Phi_m(2)$ factors with signed exponents into $2^t-1$ at odd $t\mid m$, each either 1 or $7\bmod8$, so 2 has Jacobi symbol $+1$. Hence the factor $2^{(1-r)/2}$ in the reduction of $E_r$ may always be removed.

Under failure the reciprocity identity is
$$
 \sum_{j\ {\rm negative}}\lfloor rj/m\rfloor
      \equiv J_m(r)+L_m(r)\pmod2. \tag{1}
$$
Here $L_m$ is zero apart from a possible contribution at the largest prime $q$ of $m$. Indeed a divisor $\ell$ of the cyclotomic norm that divides $n$ must satisfy $n/\ell^{v_\ell(n)}\mid\ell\pm1$ by reducing the characteristic-root ratio and applying Frobenius. The prime 2 is excluded since $m>3$. For smaller odd $\ell$ the larger prime $q$ cannot divide $\ell\pm1$. Off $n$, all valuations are even under failure, including ideal valuations by the unique degree-one place argument in the prime sieve. The dyadic Hilbert symbols are trivial since $B/R\equiv1\bmod4$.

Write $d=m/q^{v_q(m)}$. The following three cases eliminate $L_m$.

1. For $d>1$ and $q\not\equiv\pm1\bmod d$, there is no old prime contribution.
2. For $d>1$ and $q\equiv\pm1\bmod d$, compare $r$ and $r+2d$ whenever both are units modulo $m$. The reduced $\zeta_m$ has order $d$ at every prime above $q$, so the two units agree in the residue field by the geometric sum formula. Adding the two equations removes $L_m$.
3. When $d=1$, the reduction is $E_r=r\bmod q$ and the possible extra bit is the Legendre bit of $r$ modulo $q$. This equals the floor sum over **all** representatives $j$. Indeed the product of the sine quotient signs is the permutation sign of multiplication by $r$ on the full unit group, by pairing opposite residues. The cyclic group of units modulo $q^e$ has even order. Translation has negative sign exactly when its exponent in a generator is odd, equivalently when the residue modulo $q$ is a nonsquare. Thus absorbing $L_m$ merely replaces a prefix by its complementary suffix or conversely.

In every case we only have to ask whether **some** prefix or suffix gives the target bits. A surviving level is no assertion of an actual exception.

## 2. Finite certificate

The [C++17 verifier](odd.cpp) chooses the first 64 eligible odd $r\ge3$, using pairs in case 2. It forms one 64-bit vector for the target and compares the signature of each prefix and its complement to this vector. It computes $J_m(r)$ by XOR over squarefree $e\mid m$ of the Jacobi bits
$$
 \left(\frac{2^r-1}{2^{m/e}-1}\right).
$$
Reducing the numerator is Euclidean reduction of the exponents. Interchanging two exponents above one flips the bit by quadratic reciprocity. Either exponent equal to one gives bit zero. For the floors, the bit changes at each $j=\lfloor km/r\rfloor+1$ for $1\le k\le(r-1)/2$, with coincident changes added modulo two. Nonunit rows are skipped only after the changes have been applied.

| Odd levels checked | Levels needing pairs | Prefix lengths, including empty | Surviving levels |
|---:|---:|---:|---|
| 99,999 | 13,687 | 4,053,021,736 | 5, 7, 9, 13, 15, 23 |

For example the survivor at 23 has a suffix consisting of the final five of eleven representatives. At 25 every possible position of the moving endpoint is ruled out. Reproduce the [output](long.txt) in this directory.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra odd.cpp -o /tmp/lucas-odd
/tmp/lucas-odd 200001 | diff - long.txt
python3 -B individual_check.py | diff - individual_check.txt
~~~

The [separate Python check](individual_check.py) uses ordinary Jacobi symbols on actual integers, direct floors and sample Lucas terms.

## 3. Uniformly many test primes for every endpoint

For all large $Y$, uniformly in $0\le z\le1/2$, at least $\gg Y/(\log Y)^{100}$ primes $r\le Y$ have
$$
 r\equiv1\bmod4,\qquad \lfloor rz\rfloor\equiv0\bmod2.
$$

Write $L=\log Y$ and $\theta=z/2$. Take a Dirichlet approximation $a/q$ in lowest terms with $q\le Y/L^{40}$ and $|\theta-a/q|\le2L^{40}/(qY)$.

If $q\le L^{40}$ and $a>0$, use primes $r\le Y/L^{45}$ congruent to 1 modulo $4q$. Then $\{ra/q\}=a/q$ lies between $1/q$ and $1/3$ for large $Y$, and the perturbation is at most $2/(qL^5)$. Thus $\{r\theta\}<1/2$. When $a=0$, the same conclusion follows from $\theta\ge0$ and the error bound. Siegel–Walfisz gives $\gg Y/L^{86}$ such primes.

Otherwise for $1\le h\le100$ and $k=0,1,2,3$ approximate $\omega=h\theta+k/4$ by a reduced $b/s$ with $s\le Y/L^{20}$ and $|\omega-b/s|\le2L^{20}/(sY)$. We have $s>L^{20}$. Indeed a smaller denominator would imply
$$
 4hs a/q=4b-ks+O((sL^{40}/q+L^{20})/Y).
$$
The error times $q$ is $o(1)$, forcing $q\mid4hs$, impossible. By choosing the Dirichlet bound with the exact integer cutoff the approximation also has error at most $1/s^2$. Vaughan's bound for the von Mangoldt exponential sum gives
$$
 \ll (Y/\sqrt s+Y^{4/5}+\sqrt{Ys})L^4=o(Y).
$$
Removing prime powers and replacing prime weights by $\log Y$ costs $o(Y)$ by the prime number theorem. Additive orthogonality restricts to $1\bmod4$. The resulting fixed-frequency bounds imply a positive proportion in $[0,1/2)$, for example by a degree-100 Selberg minorant of the interval with integral $1/2-1/101$. This proves the uniform assertion.

## 4. A common set of prime indices

Take $Y=(\log X)/4$ and consider $p>Y$ prime. At $m=p$ absorb the old-prime correction as in case 3. A suffix contributes the full sum plus a prefix. Encode the latter by the last included integer $k$, allowing zero, and put $z=k/p$. For tests $r\equiv1\bmod4$ put $u=\lfloor rz\rfloor$. By reversing the floor sum the prefix bit is
$$
 uk-\sum_{i=1}^u\lfloor pi/r\rfloor\bmod2.
$$
When $u$ is even this depends only on the odd lift of $p\bmod r$ and is unchanged by negating that residue, since the sum at $-p$ differs by $u$ modulo two. The full sum has the same property since it is the Legendre bit $(r/p)=(p/r)$ and $r\equiv1\bmod4$.

The target $J_p(r)$, however, flips under negation. Reciprocity changes it by a fixed bit to the Jacobi bit of $2^p-1$ modulo $2^r-1$. Replacing $p$ by its negative multiplies the residue by $-2^{-p}$, of Jacobi symbol $-1$. Thus at most half the nonzero classes are possible.

The tuple of values $\lfloor rz\rfloor$ over all tests has only $O(Y^2)$ possibilities by counting discontinuities. For each tuple and either orientation, §3 supplies $\gg Y/(\log Y)^{100}$ tests excluding half the nonzero classes. Their product is at most $\exp((1+o(1))Y)<X$ by the prime number theorem. CRT and counting complete residue blocks give at most $2X\cdot2^{-\#\text{tests}}$ candidate integers. Summing over the tuples and orientations and adding $p\le Y$ proves the claim after reducing $c$.

Standard analytic inputs are the Siegel–Walfisz theorem, Vaughan's exponential sum estimate and the Selberg trigonometric approximation for an interval. See H. Davenport, *Multiplicative Number Theory*, and H. Iwaniec and E. Kowalski, *Analytic Number Theory*. The number-field comparison uses [the prime sieve](prime-sieve.md). This deduction has not been formalized or externally reviewed. No priority is claimed.
