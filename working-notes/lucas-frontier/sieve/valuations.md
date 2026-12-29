# Which part of a Lucas term is new?

Fix coprime nonzero integers $P,Q$, and assume $U_j\ne0$ at every positive index for the recurrence
$$
 U_0=0,\quad U_1=1,\quad U_{j+2}=P U_{j+1}-Q U_j.
$$
Write $\Delta=P^2-4Q$. A witness at $n$ is a prime outside $\Delta$ making its first appearance at $n$ with odd valuation. The following **reductions are checked in Lean**, for both signs of the discriminant. The question of whether a witness always exists beyond a threshold is still open here.

## At a prime power

For a prime $p\nmid\Delta$ and $a\ge1$, [tower_iff](NewPowers.lean) gives
$$
 \text{no witness at }p^a
 \quad\Longleftrightarrow\quad
 |U_{p^a}|=y^2 |U_{p^{a-1}}|\quad\text{for some integer }y\ge0.
$$
For example, the Pell sequence has $P=2,Q=-1$ and $\Delta=8$. At $3^2$ the quotient is $985/5=197$, a prime, so 197 is a witness.

![In the Pell example dividing the ninth term by the third removes the old factor 5.](valuations.svg)

Why is the entire quotient available? At a prime power, the preceding power already collects every proper divisor of the index. The only prime that could still be old in the quotient is $p$. In characteristic $p$, equality of the two roots raised to $p^a$ implies equality of the roots by injectivity of Frobenius. This would put $p$ in the discriminant.

## At arbitrary indices

Use the signed factors $B_n$ determined by
$$
 U_n=\prod_{d\mid n,\ d>1}B_d .
$$
For $n>1$, remove from $|B_n|$ all powers of primes dividing $n$. Then the remaining integer is a square if and only if there is no witness at $n$. More generally let $M>0$ encode any further primes to ignore. The result after removing the primes of $Mn$ is a $k$-th power if and only if all retained primitive valuations are divisible by $k$, for any $k\ge2$. See [signed_square_iff and removed_power_iff](IntegerValuation.lean).

Two consequences help in the [common-exponent argument](gcd-height.md).

* If $M$ contains 2 and all prime factors of $\Delta$, let $A$ be $|B_n|$ with just the primes of $M$ removed. If all retained primitive valuations are multiples of $k$, then $A=\gcd(A,n)y^k$ with $\gcd(A,n)$ squarefree. This is [old_times_power](NewPowers.lean).
* For a multiplier $m>0$, prime $p\nmid\Delta U_m$ and $a\ge1$, suppose $p$ divides neither neighbor $r\pm1$ of any prime $r\mid m$. This holds for example if $p>m+1$ and $p\nmid\Delta U_m$. Then $|B_{mp^a}|$ itself is a $k$-th power exactly when all primitive valuations are multiples of $k$. In [mixed_power_iff](NewPowers.lean), Frobenius excludes $p$ as above, using $U_m$. For an old prime $r\ne p$, the reduced root ratio would have order divisible by $p$ and dividing $r-1$ or $r+1$.

## Two ways to see the old valuation

Suppose an odd prime $p\mid n$ outside $\Delta$ divides $B_n$, and put $m=n/p$. Frobenius gives $p\mid U_m$. The sampled sequence has trace $X=V_m$, where $V_j$ is the sum of the two $j$-th powers of the roots, and product $Y=Q^m$. Its discriminant is $X^2-4Y=\Delta U_m^2$, divisible by $p^2$. Thus the two-root formula can be replaced modulo $p^2$ by its repeated-root value. More precisely, if $T_j$ is the Lucas sequence with coefficients $X,Y$, induction on the recurrence gives
$$
 2^j X T_j\equiv 2j X^j\pmod{X^2-4Y}.
$$
At $j=p$, $p\nmid X$ because the two $m$-th powers coincide and are nonzero modulo $p$. The right side has valuation one. Since $B_n$ divides $T_p=U_n/U_m$, it also has valuation one. This gives [integer_old](IntegerValuation.lean) without assuming a local ring.

For an independent local proof, [CyclotomicValuation](CyclotomicValuation.lean) works modulo the square of a prime ideal $I$ above $p$. If $x$ is the root ratio, put $z=x^m$. For $z\equiv1\bmod I$ and $p$ odd, summing the first-order expansions yields
$$
 1+z+\cdots+z^{p-1}\equiv p+\frac{p(p-1)}2(z-1)\equiv p\pmod{I^2}.
$$
When $p\notin I^2$ this rules out a second power of $I$ in $\Phi_n(x)$ by polynomial divisibility. [LucasValuation](LucasValuation.lean) derives the homogeneous formula $B_n=\beta^{\varphi(n)}\Phi_n(\alpha/\beta)$ in a characteristic-zero local domain containing both roots with $p\nmid Q\Delta$. Here $\beta$ is invertible because $\alpha\beta=Q$. The local proof takes existence of this ring as input. Its general transfer lemmas allow index-dependent denominators, but the end-to-end recurrence specialization here is for Lucas sequences.

## Formal scope and reproduction

[SignedFactors](SignedFactors.lean) extends the earlier [prime-power entry construction](../../lean/FirstPrimes/RankFactors.lean). Assign each prime power to the first index where it divides the term, using nonvanishing in place of positivity. Recover the sign at each index by multiplying the sign of the term by the signs already assigned at proper divisors. This constructs the integer factors even when terms change sign. The Lean recurrence uses an additive coefficient $C=-Q$, so that $P^2+4C=\Delta$.

With the [Lean project](../../lean/README.md) and mathlib available, run the following from this directory in Bash. The script compiles all five files from source. [Axiom report](valuations-lean.txt).

~~~sh
set -o pipefail
bash verify_valuations.sh | diff - valuations-lean.txt
~~~

The height and logarithmic-form estimates are separate paper arguments. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, implementation and exposition. Independent review is pending.
