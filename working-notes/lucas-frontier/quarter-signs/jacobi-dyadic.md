# Testing mixed odd parts at every dyadic valuation

Research draft for independent review. This gives an arithmetic route for positive nonsquare $Q\equiv1\pmod4$, $P\equiv2\pmod4$, where the known quarter comparison fails. The result is for specified sets of indices. It does not give an eventual threshold.

## 1. A difference of Jacobi tests

Suppose $P,Q$ are nonzero coprime integers with $P^2>4Q$ and either $P$ even or $4\mid Q$. Replace $P$ by $|P|$ and use the standard Lucas notation $U_j$, $V_j=\alpha^j+\beta^j$, $C_j(P,Q)=\Phi_j(\alpha,\beta)$ for $j>2$. Let $M=\ell^b L$ with $\ell$ an odd prime, $b>0$, $L>1$ odd and $\ell\nmid L$. For $a\ge0$ put
$$
 P_a=V_{2^a},\quad Q_a=Q^{2^a},\quad
 \kappa_a=[Q_a\equiv1\pmod4],\quad
 B_a=\left(\frac{C_L(P_a,Q_a)\,\Phi_L(1)^{\kappa_a}}{\ell}\right).
$$
Here $\Phi_L(1)$ uses the ordinary univariate polynomial. Set $B_{-1}=1$. **If $2^a M\ge13$ and $B_a B_{a-1}=-1$, then a primitive divisor of odd multiplicity outside the discriminant exists at $2^a M$.**

Indeed $P_a$ is positive and coprime to $Q_a$. The parity hypothesis persists since $V_j$ is even for even $P$, and $4\mid Q$ implies $4\mid Q_a$. The new discriminant equals $(P^2-4Q)U_{2^a}^2>0$. Write $N_a=C_M(P_a,Q_a)$ and $T_a=U_L(P_a,Q_a)$. The [Jacobi table](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/jacobi-table.md) gives
$$
 (T_a/N_a)=B_a,
$$
since $M/\gcd(L,M)=\ell^b$. These are Jacobi symbols with odd positive denominator. This is precisely the mixed odd index case of the cited calculation and uses Granville's corollaries on the samples.

For $a>0$, $N_a=N_{a-1} C_{2^a M}(P,Q)$ by the factorization of the cyclotomic polynomial after substituting powers of two. Moreover
$$
 P_{a-1}T_a=U_{2L}(P_{a-1},Q_{a-1}).
$$
The symbol of $P_{a-1}$ against $N_{a-1}$ is one by the companion entry at subscript one. Also $M/\gcd(2L,M)=\ell^b$, so the same table gives $(T_a/N_{a-1})=B_{a-1}$. When the two signs differ, neither is zero. Dividing the symbols yields $(T_a/C_{2^a M})=-1$. At $a=0$ this is immediate. Hence the positive cyclotomic factor is nonsquare. The [Return theorem](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/return-rank.md) implies this suffices at $n\ge13$ with two distinct odd prime factors. The method allows arbitrary exponents on $\ell$.

## 2. A coefficient-uniform family with two varying odd primes

Take $Q\equiv1\pmod4$, including nonsquares. For every odd prime $\ell\nmid Q(P^2-4Q)$ and any prime $p$ satisfying
$$
 p\equiv1\pmod{\ell^2-1},\qquad (p/\ell)=-1,
$$
the index $\ell^b p^c$ works for **every** $b,c>0$. There are infinitely many choices by CRT and Dirichlet, even after fixing $\ell$. In fact the roots reduce to distinct units in $\mathbb F_{\ell^2}$. Raising either to $p$ fixes it, so $C_{p^c}(P,Q)\equiv1\pmod\ell$ by the quotient formula. Thus $B_0=-1$. If instead $Q\equiv3\pmod4$ and $\ell\nmid PQ(P^2-4Q)$, the same argument gives $B_0=1$, $B_1=-1$ since the squared roots are still distinct. This gives all $2\ell^b p^c$ under those conditions.

## 3. Unrestricted exponents including the power of two

Now take $Q\equiv1\pmod4$, $P^2\equiv18Q\pmod{31}$. This includes $(P,Q)=(42,5)$ and $(26,41)$. At every index
$$
 2^a31^b p^c,\qquad a\ge0,\quad b,c\ge1,\quad
 p\equiv11\pmod{15},\quad(p/31)=1
$$
with $p$ prime, there is a witness.

Indeed if $\ell\nmid Q$ and $P^2/Q\equiv(g+1)^2/g\pmod\ell$ with $g\ne0,\pm1$, the roots reduce in $\mathbb F_\ell$ with ratio $g$, by taking $\beta=P/(g+1)$, $\alpha=g\beta$ there. Coprimality here excludes $31\mid Q$. Take $g=7$ of order 15. If $y=g^{2^a}$ then $C_{p^c}(P_a,Q_a)$ differs from
$$
 \frac{y^{p^c}-1}{y^{p^{c-1}}-1}
$$
by a square factor since $\varphi(p^c)$ is even. The exponents modulo 15 alternate between $1,11$. Thus it suffices to calculate the character of $(y^{11}-1)/(y-1)$.

| $a\bmod4$ | $y$ | quotient modulo 31 | Legendre sign |
|---|---|---|---|
|0|7|29|−|
|1|18|18|+|
|2|14|3|−|
|3|10|2|+|

Consequently $B_a=(-1)^{a+1}$, including the factor $\Phi_{p^c}(1)=p$ of positive character. Section 1 proves the claim. If $4\mid Q$, the argument works without the condition $(p/31)=1$, since there is no correction factor at any level.

## 4. Unbounded support size and prime sizes

Assume $P^2\equiv368Q\pmod{379}$ under the hypotheses of §1. Here both odd residues of $Q$ modulo four and $4\mid Q$ are allowed. For example $(18,5)$, $(38,41)$ and $(31,16)$ work. Let $p_1,\ldots,p_k$ be any distinct odd primes, $k\ge2$, with
$$
 p_i\equiv25^{\epsilon_i}\pmod{63},\qquad \epsilon_i\in\{1,-1\}.
$$
These two classes are $25,58$. Put $L=\prod_i p_i^{c_i}$ with all $c_i\ge1$. If
$$
 \sum_i\epsilon_i(c_i+1)\equiv0\pmod3,
$$
then **every** $2^a379^b L$ with $a\ge0$, $b\ge1$ has a witness. In particular choose any positive multiple of three for $k$, all primes in the class 25 and all $c_i=1$. The number of primes and their sizes can grow independently. The congruence also allows arbitrary increments by three on each exponent.

Here $g=14$ has order 63 at 379 and $(g+1)^2/g\equiv368$. Again $379\nmid Q$. The reduction of $C_L(P_a,Q_a)$ differs by a square from
$$
 \prod_{J\subseteq\{1,\ldots,k\}}
 (y^{L/\prod_{j\in J}p_j}-1)^{(-1)^{|J|}},
 \qquad y=g^{2^a}.
$$
All factors are nonzero since every $p_i$ is prime to 63. The order of 25 modulo 63 is three. To count the occurrences of its powers with odd multiplicity use $\mathbb F_2[X]/(X^3-1)$. With $e=\sum_i\epsilon_i c_i$ the word is
$$
 X^e\prod_i(1+X^{-\epsilon_i})=X+X^2.
$$
Indeed $1+X^{-\epsilon}=X^\epsilon(X+X^2)$, $X+X^2$ is idempotent and $e+\sum\epsilon_i=0\bmod3$. Therefore the character sought is that of $(y^{25}-1)(y^{58}-1)$. Also $\Phi_L(1)=1$ as $k\ge2$. Here is the full calculation since $2^6\equiv1\pmod{63}$.

| $a\bmod6$ | $y^{25}-1$ | $y^{58}-1$ | Legendre sign |
|---|---|---|---|
|0|164|32|−|
|1|315|330|+|
|2|178|29|−|
|3|204|141|+|
|4|334|76|−|
|5|40|243|+|

Again $B_a=(-1)^{a+1}$ as required. These progressions are arithmetic sufficient conditions, with no claim to a density improvement over the project's other methods.

## 5. The limit of this calculation

For positive nonsquare $Q\equiv1\pmod4$ and $P=2h$ with $h$ odd, one reason to investigate the Jacobi calculation is that the direct first splitting has a trivial comparison at two. With $C=P/\sqrt Q$, the quadratic extension at two is unramified or split. The reduction of $\sqrt Q$ is 1, so $C-2\in4\mathcal O$ there. For cyclotomic traces $\xi$ with $\xi+2$ dyadically invertible, the element
$$
 W=(\xi+C)/(\xi+2)
$$
is therefore one modulo four. Such a unit gives a split or unramified quadratic extension (use the polynomial $X^2+X+(1-W)/4$), so pairs trivially with units. The second splitting used when $Q$ is square would require $\sqrt{2+C}$ in a totally real field. Here $2+C$ has a negative conjugate because $C>2$ and $Q$ is nonsquare. These facts explain the loss of those two specific arguments. They do not exclude another arithmetic comparison.

[Integer checks](check_jacobi_dyadic.py), run alongside [check_transfer.py](check_transfer.py) with Python 3.10+, reproduced 2,915 symbol cases across eleven pairs, with 1,013 negative differences verified against direct removal of earlier primes and the discriminant. The checker verifies both finite field tables and 3,108 signed exponent patterns, plus the six direct examples for $p=41$ in §3 at $n=1271,2542,5084$. There is no general lower bound here on the number of successful differences for a given pair or index.
