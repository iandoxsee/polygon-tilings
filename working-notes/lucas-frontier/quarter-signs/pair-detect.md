# One prime tests every exponent on a pair of moving primes

[Checks](check_pair_detect.py) · [Earlier mixed towers](../sieve/mixed-tower.md) · [Neighboring terms](../sieve/block-neighbors.md)

**Proof draft for review.** Fix nonzero coprime integers $P,Q$ with nontorsion root ratio. Write $\Delta=P^2-4Q$ and $U_0=0,U_1=1,U_{k+2}=PU_{k+1}-QU_k$. A witness at $n$ is a prime outside $\Delta$ which first divides $U_n$ at this index and has odd valuation.

**Conclusion.** In each case below there is a reduced arithmetic progression such that for **every two distinct primes** $p,q>30$ in it, every $p^i q^j$ with $i,j\ge1$ has a witness.

* Every fixed sequence with nonreal roots.
* Every fixed sequence with real roots for which neither $\Delta$ nor $Q$ is a positive square or twice a positive square.
* Further real examples including $(56,15)$ and $(2,-1)$.

The progression depends on the fixed coefficients. The first two cases give infinitely many choices of auxiliary prime. The criterion often allows more than a single progression. It does not prove the conclusion for all pairs.

## 1. Two diagonals

The [neighbor congruence](../sieve/block-neighbors.md) shows that testing $C_{pq}=\Phi_{pq}(\alpha,\beta)$ at primes dividing $U_{p\pm1}$ and $U_{q\pm1}$ sees only square residues, except for the stated collision with the lower index. In the remaining real coefficient classes the [Jacobi table](../sieve/jacobi-table.md) gives $(U_k/C_{pq})=1$ for $k$ coprime to $pq$. Since $C_{pq}\equiv1\pmod4$, reciprocity gives the same answer on reversing the symbol for odd positive $U_k$. Splitting the modulus into individual primes matters.

Take an odd prime $\ell\nmid Q\Delta$, $g=\alpha/\beta$ over $\mathbb F_{\ell^2}$, and $d=\operatorname{ord}(g)>1$. This is the first positive index with $\ell\mid U_d$. Put $z=\alpha^d=\beta^d$ in the residue field, so $z\in\mathbb F_\ell^\times$ by Frobenius and $z^2=Q^d$. Then
$$
 U_{k+d}=zU_k,\qquad U_{-k}=-Q^{-k}U_k
 \quad\text{in }\mathbb F_\ell.
$$
For odd $k$ prime to $d$ put $f(k)=(U_k/\ell)$ in multiplicative signs. This is periodic modulo $2d$. Negating a subscript multiplies its value by the fixed sign $(-Q/\ell)$. Shifting by $d$ when $d$ is even multiplies it by $(z/\ell)$.

For odd primes $p<q$ prime to $d$, set $w=p^{i-1}q^{j-1}$. Cyclotomic factorization gives
$$
 \left(\frac{C_{p^i q^j}}{\ell}\right)=f(w)f(pw)f(qw)f(pqw). \tag{1}
$$
All terms are units. Replacing either multiplier $p,q$ on the right by any odd number congruent to it **up to sign modulo $d$**, with $w$ kept fixed, preserves the product. Two factors pick up the same sign, since all other arguments are odd. For odd $d$ the translated odd lifts already agree modulo $2d$.

Consequently when $d\mid p-q$ or $d\mid p+q$,
$$
 \left(\frac{C_{p^i q^j}}{\ell}\right)=f(w)f(p^2w). \tag{2}
$$
At $pq$ this is exactly $(U_{p^2}/\ell)$. Thus individual primes of $U_{p-q}$ or $U_{p+q}$ transfer information from the ordinary term $U_{p^2}$. This holds for split and nonsplit roots.

## 2. Two ways to reverse the sign

Take $\ell\equiv3\pmod4$ and a unit $r$ modulo $d$. In either row take $p,q\equiv\pm r\pmod d$ independently.

| Rank | Condition | Reason for $f(p^2w)=-f(w)$ |
|---|---|---|
| Odd $d$ | $r^2\equiv-1\pmod d$ | $Q$ is square since $z^2=Q^d$, and $p^2\equiv-1\pmod{2d}$ |
| $8\mid d$ | $r=1+d/2$ | $p^2\equiv1+d\pmod{2d}$ and $z=-Q^{d/2}$ is nonsquare |

For the second row $g^{d/2}=-1$ gives the value of $z$. Also $d^2/4$ is divisible by $2d$ and $w$ is odd. Thus (2) gives a nonsquare for every exponent pair. In the odd row, negating a subscript needs $\ell\equiv3\pmod4$ to give a negative test. A negative square $Q$ precludes such an odd rank since $Q$ would be nonsquare there.

More generally it suffices that $f(r^{t+2})=-f(r^t)$ for all $t\ge0$, taking an odd lift of $r$. Indeed $w\equiv\pm r^{i+j-2}\pmod d$, and the two signs in (2) change by the same factor under the corresponding sign and translation. Check a single period of the powers modulo $2d$. This permits $\ell\equiv1\pmod4$ as well. The periodic test is related to [Mixed towers](../sieve/mixed-tower.md). The two rows exploit sign reversal, and §§4–5 supply primes for fixed coefficients.

## 3. Excluding a signed twist

For real roots the draft [Return theorem](../sieve/return-rank.md) gives a witness as soon as the positive factor is nonsquare at these mixed indices $n\ge13$. The following independent rule works for either root type. Suppose $p<q$ are odd, $q\nmid\Delta$ and $n=p^i q^j>30$. A minus sign in (1) suffices if
$$
 q\not\equiv\pm1\pmod p,\qquad\text{or}\qquad
 \left(\frac{q}{\ell}\right)
 \left(\frac{-1}{\ell}\right)^{[ (\Delta/q)=-1 ]}=1.       \tag{3}
$$
For the two displayed rows of §2 the second condition is simply $(q/\ell)=(\Delta/q)$.

Indeed a prime $s$ of $C_n$ avoids $Q$ and the reduced root ratio has order $n/s^{v_s(n)}$ dividing $s\pm1$. Only $q$ can be an index prime there. Each other prime has order $n$, is primitive and has the same valuation in $U_n$. Under failure write $C_n=\sigma q^e y^2$ with $\sigma=\pm1$, $e\ge0$, and $y$ supported on off-index primes. Each such prime is $\pm1\bmod n$, giving $y^2\equiv1\pmod n$. Also $C_n\equiv1\pmod p$. Indeed it is the ratio of $\Phi_{q^j}$ at the roots raised respectively to $p^i$ and $p^{i-1}$. The denominator is nonzero modulo $p$ since order $q^j$ is impossible there, and the two reductions agree by Frobenius. If $p\mid Q$ the denominator is still a unit.

If $e=0$ this forces $\sigma=1$. Otherwise $p^i\mid q-(\Delta/q)$ by the order, with the sign fixed by Frobenius, so $\sigma=(\Delta/q)^e$. Thus odd $e$ requires precisely the character of the signed prime $(\Delta/q)q$ at $\ell$. Even $e$ gives an actual square. This proves (3). In the odd-rank row even without a character check, $q=kp\pm1$ requires $d\mid(k\pm1)^2+1$ for some sign by $q\equiv\pm p\pmod d$ and $p^2\equiv-1\pmod d$. Hence $k\ge\sqrt{d-1}-1$.

## 4. Supply for every nonreal pair

Normalize $P>0$. Write $\alpha=\sqrt Q e^{i\theta}$ with $0<\theta<\pi/2$. Nontorsion implies $\theta/(2\pi)$ irrational. At primes $d\equiv1\pmod{12}$,
$$
 U_d\equiv\begin{cases}3\pmod4& Q\equiv2\pmod4,\\
                         1\pmod4&\text{otherwise}.\end{cases}
$$
For even $Q$ expand the recurrence polynomial through the linear term $P^{d-1}-(d-2)QP^{d-3}$. For even $P$ use $(-Q)^{(d-1)/2}$. When both are odd the companion matrix has order three modulo two and its sixth power is the identity modulo four.

By Vinogradov's theorem on irrational rotations along primes, infinitely many such $d$ have $U_d>0$ if $Q\equiv2\pmod4$, or $U_d<0$ in the other cases. Indeed $U_d$ has the sign of $\sin(d\theta)$. Restricting to the progression follows by finite additive Fourier expansion modulo twelve since every nonzero Fourier mode of the angle stays irrational after adding a rational. The prime number theorem for progressions gives the constant mode. Thus $|U_d|\equiv3\pmod4$ for these $d$.

Some prime $\ell\equiv3\pmod4$ divides $|U_d|$. It avoids $Q$ and cannot divide $\Delta$, since a repeated nonzero root would require $\ell=d$, impossible modulo four. Its rank is exactly the prime $d$. The first row of §2 now applies since $d\equiv1\pmod4$. Take $d$ large enough to miss $\Delta$ and impose
$$
 p,q\equiv1\pmod{4|\Delta|\ell}.
$$
This is compatible by CRT with $p,q\equiv r\pmod d$ and forces (3). Dirichlet supplies arbitrarily large primes. Different ranks give different auxiliary primes. This proof also allows $d\equiv1\pmod{12M}$ for any fixed $M$ by the same equidistribution.

## 5. Supply for real pairs

Suppose $\Delta>0$ and neither $\Delta$ nor $Q$ is a positive square or twice a positive square. There exist infinitely many primes $\ell$ with
$$
 \ell\equiv7\pmod8,\qquad (\Delta/\ell)=(Q/\ell)=-1.
$$
Indeed prescribe the signs $-,+,-,-$ on the rational square classes of $-1,2,\Delta,Q$. These assignments are consistent. In any relation the odd prime supports of $\Delta,Q$ cannot cancel each other because $\gcd(\Delta,Q)\mid4$. The class of $\Delta$ has a nonempty odd support, so cannot participate. If $Q$ lacks odd support its class is $-1$ or $-2$, each with the prescribed sign. The multiquadratic splitting theorem, or quadratic reciprocity and Dirichlet, gives the assertion.

The roots reduce as conjugates, so $g^{(\ell+1)/2}=\alpha^{(1-\ell)(\ell+1)/2}=(Q/\ell)=-1$. Hence its order $d$ has the full two-part of $\ell+1$, at least eight. Apply the second row of §2 and Return, taking primes in the reduced class $1+d/2\pmod d$. The ranks are unbounded since fixed rank forces $\ell$ to divide a fixed nonzero term.

## 6. Examples and scope

[The checker](check_pair_detect.py) gives these certificates. The signs $\pm r$ are allowed independently.

| $(P,Q)$ | $\ell$ | $d$ | $r$ |
|---|---:|---:|---:|
| $(56,15)$ | 239 | 5 | 2 |
| $(232,15)$ | 59 | 29 | 12 |
| $(42,5)$ | 1559 | 5 | 2 |
| $(2,-5)$ | 2347 | 17 | 4 |
| $(2,-9)$ | 7 | 8 | 5 |
| $(2,-1)$ | 31 | 30 | 7 |
| $(2,5)$ | 19 | 5 | 2 |
| $(1,2)$ | 271 | 17 | 4 |

The last two have nonreal roots and use (3). At $(2,5)$ the auxiliary prime $19$ comes from $U_5=-19$. At $(2,-1)$ use the full period check of §2. For $(56,15)$ and $(42,5)$ every pair of distinct odd primes $\equiv\pm2\pmod5$ works with all positive exponents by Return.

In every case with a common progression, the same progression after deleting finitely many primes also works at **each single prime power** by [Free prime](../sieve/free-prime.md) at primes, [Squareful real](../sieve/squareful-real.md) for repeated real powers, and [Linear](../sieve/linear.md) in the nonreal case. This last observation imports those proofs. The diagonal identity and the elementary signed twist check are independent of them.

## 7. Simultaneous nonreal sequences inside any prescribed progression

Given **any finite family of fixed nonreal sequences** as above and any reduced class $b\bmod M$, one can refine this class to a reduced class in which every pair of distinct primes above 30 works for all positive exponents simultaneously for the entire family.

First lift $b$ to any unit class modulo $4M\prod_i |\Delta_i|$. On it each $(\Delta_i/q)$ is a fixed sign $s_i$ for primes $q$. Choose the odd ranks $d_i$ and auxiliary primes $\ell_i$ from §4, successively avoiding every prime divisor of this enlarged modulus and all earlier primes. This is possible since both primes tend to infinity along the supply, by $d_i\mid\ell_i\pm1$. At each $d_i$ impose one chosen square root of $-1$. At each $\ell_i$ impose any nonzero class of character $s_i$. CRT gives a single reduced progression. Equations (2) and (3) apply to every sequence in the list. This conclusion uses neither the real-root Return theorem nor a density estimate for exceptional pairs.

The Python checker tests the eight displayed periods, 2,188 cyclotomic signs including 30 old factors, 838 direct primitive-part calculations and 2,499 nonreal residue cases. These checks do not verify the infinite supply arguments.
