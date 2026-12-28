# Counting repeated prime factors by isolating a single term

**Proposed theorems for independent review.** Take ordered tuples of $t$ distinct primes up to $X$. For fixed $t\ge2$, outside at most

$$
O_t(X^{t-3/10}\log X)
$$

tuples, **every** $m>2$ formed by multiplying any of those primes, with any repetitions, has an odd prime outside $m$ occurring to odd valuation in its primitive Pell factor $L_m$. In particular this addresses $p^2q$ with both primes varying. By the [separate irreducibility criterion](irreducibility.md), after discarding tuples containing primes at most 13, this would give irreducibility over the rationals of Stanley's original polynomial at every width $m-1$ so obtained.

That gives a rate for the [earlier all-powers result](all-powers.md), and allows $t$ to grow as below. The rate concerns prime tuples. A small exceptional set can contain every twin pair. We do not obtain finiteness at $p^2q$. Ian Doxsee used Astra extensively for exploration, proofs, code and writing. We make no priority claim.

## 1. Example with a repeated prime

The four Pell indices in $L_{p^2q}=P_{p^2q}P_p/(P_{p^2}P_{pq})$ have the following exponents.

~~~text
                     p exponent
                     1           2
    q exponent 1     pq          p²q
               0     p           p²
~~~

Use auxiliary primes with $\ell-1=sR$ as in the [Lucas density proof](lucas-density.md#2-uniform-supply-of-auxiliary-primes). Hold $p,q$ fixed modulo $s$ and call their residues modulo the large prime $R$ respectively $x,y$. We can perform both changes below on formal residues, with $T$ a small prime.

| Change | Fixed indices modulo $R$ | Effect on $xy$ |
|---|---|---|
| $y\mapsto Ty$ | $p,p^2$ | multiply by $T$ |
| $(x,y)\mapsto (T^{-1}x,T^2y)$ | $p^2q$ | multiply by $T$ |

Take the two original and doubly changed character tests in the numerator, the two singly changed tests in the denominator. Three terms cancel. Only the one at $pq$ remains, at scales $1,T,T^2$. The last scale supplies a root that cannot cancel. This fixes the difficulty with changing just one coordinate at a time, where **both** $pq$ and $p^2q$ would survive.

## 2. Uniform statement

Write $B=10^{-4}\log X/\log\log X$. For $2\le t\le B/3$, the proportion of exceptional tuples in the opening claim is at most $X^{-0.29}$ for sufficiently large $X$. We prove the following more general assertion at the same time.

* Use all [Lucas and Lehmer parameters](lucas-density.md#1-statement) $A,Q$ with $|A|,|Q|\le(\log X)^K$, nonzero $AQD$ for $D=A-4Q$, and nontorsion root ratio $g$. Let $2\le k\le(\log X)^K$ be an integer, for fixed $K>0$.
* Simultaneously for all these choices and all indices $m$ whose prime support is a subset of the tuple of size **at least two** with total exponent $\Omega(m)\le B$, there is a prime $\lambda\nmid 2AQDm$ with $k\nmid v_\lambda(C_m)$, apart from at most the same proportion $X^{-0.29}$ of tuples. As in the density proof this is a prime appearing for the first time at $m$.

For each fixed real Lucas sequence with unit root product as in the [unit note](lucas-units.md), the **square exclusion** extends to every positive total exponent and every nonempty support, for sufficiently large $X$ outside the same exceptional proportion. This last conclusion uses the trace argument and finiteness for powers of one prime. It makes no assertion about all $k$ for unbounded exponents.

## 3. Building the changes

Set $Y=\sqrt X$. First set aside tuples containing a prime at most $Y$ or two primes $p,q$ with $p\mid q\pm1$. Choose $r\ge2$ coordinates, with primes $u_i$ and exponents $a_i\ge1$, and write $E=\sum a_i\le B$. Put

$$
\mathcal B=\prod_i\{a_i-1,a_i\},\quad M_b=\prod_i u_i^{b_i},\quad
\epsilon_b=(-1)^{\sum_i(a_i-b_i)} .
$$

The homogeneous cyclotomic product for $m=\prod u_i^{a_i}$ is

$$
C_m=\beta^{\varphi(m)}\prod_{b\in\mathcal B}(g^{M_b}-1)^{\epsilon_b}.
$$

Choose auxiliary primes $\ell\in(Y/2,Y]$ exactly as in [Section 2 of the density proof](lucas-density.md#2-uniform-supply-of-auxiliary-primes), one per $R$. Thus $R>Y^{3/5}$, $s<Y^{2/5}$, $2k\mid s$, $g=\gamma\zeta$ with $\gamma^s=1$ and $\zeta$ of order $R$. Take a character $\chi$ of order $k$. Fix the residues of the $u_i$ modulo $s$ and vary $x_i=u_i\bmod R$ independently and uniformly in $\mathbb F_R^\times$. The character of the prefactor is fixed by the formula for $\varphi(m)$. Each remaining factor has form

$$
G_b\zeta^{x^b}-1,\qquad G_b=\gamma^{M_b},\qquad x^b=\prod_i x_i^{b_i}.
$$

No such factor vanishes since $x^b\ne0$. These formulas define the test on formal residues without requiring primality.

We want a corner $c\in\mathcal B$ and a list of $h\le r+1$ integer vectors $v_j$ such that every other corner $b$ has $b\cdot v_j=0$ for some $j$, whereas $D_j=c\cdot v_j>0$ for every $j$ and $\sum D_j\le4E$.

* If all exponents are one take $c=a$ and the coordinate unit vectors.
* Otherwise put the smallest exponent at least two in position 1 and take $c=(a_1-1,a_2,\ldots,a_r)$. For every $i>1$ handle $b_1=a_1-1$, $b_i=a_i-1$ by the vector with entries $(1-a_i,a_1-1)$ at positions $(1,i)$ and zero elsewhere. This gives $D_j=a_1-1$. If $a_i=1$, use just the $i$th unit vector instead, giving $D_j=1$. These changes together cost at most $\sum_{i>1}a_i$.
* For $b_1=a_1$, handle the two values $w=a_2,a_2-1$ of $b_2$ by vectors $(-w,a_1,0,\ldots,0)$. Their dot products with $c$ are $a_2$ and $a_1+a_2-1$, respectively. This proves all the required bounds.

Choose a prime $T\le100\log Y$ coprime to $s$. Change $x_i$ to $T^{v_{ji}}x_i$ modulo $R$ for change $j$. Negative powers mean inverses. For a fixed integer multiplier $b_0$ prime to $\ell$, test whether $\chi(b_0 C_m)=1$. Multiply the tests over all subsets $S$ of changes, with signs $(-1)^{h-|S|}\epsilon_c$ as exponents. The constant parts cancel. Each unwanted corner cancels by pairing subsets differing at a change with zero dot product. What remains is

$$
F(z)=\chi\left(\prod_S(G_c\zeta^{z T^{D(S)}}-1)^{(-1)^{h-|S|}}\right),
\qquad z=x^c,\quad D(S)=\sum_{j\in S}D_j .
$$

## 4. When the surviving exponent is restricted to a subgroup

The residue $z$ is uniform on a multiplicative subgroup $H$ of $\mathbb F_R^\times$ of index $d=\gcd(R-1,c_1,\ldots,c_r)\le E$. We must control the average on this subgroup, even if all $c_i$ are even. For example with $a=(15,36)$, every possible corner has a common factor greater than one in its two coordinates. Our choice $(14,36)$ gives $d=2$ for every odd $R$.

Choose $N=100E$ distinct primes $W_i\le100\log Y$ avoiding $sT$. There are enough by the prime number theorem and the following bound on exclusions. Primes above $\sqrt{\log Y}$ dividing $sT$ number at most $2\log(sT)/\log\log Y$, and smaller primes cost at most $\sqrt{\log Y}$. Each $W_i^d$ belongs to $H$ modulo $R$. By invariance and Cauchy–Schwarz,

$$
|\mathbb E_H F|^2\le d\,\mathbb E_{z\in\mathbb F_R^\times}
 \left|N^{-1}\sum_{i=1}^N F(W_i^d z)\right|^2 .
$$

Off the diagonal, replace $\zeta^z$ by $y^s$ for $y$ uniform in $\mathbb F_\ell^\times$, adding the identity at cost $O(1/R)$ with bounded values there. In $F(W_i^d z)\overline{F(W_j^d z)}$ reduce powers modulo $k$ to $0,\ldots,k-1$. This gives a polynomial inside the character with factors

$$
G_c y^{s W_l^d T^{D(S)}}-1,\qquad l=i,j .
$$

There is a simple root from $l=i$ and the full subset. Solve that equation with the $W_i$ and $T$ parts of the order of $y$ exactly $W_i^d$ and $T^{\sum D_j}$. Indeed $G_c$ has order dividing $s$, so first take a solution of order prime to $W_iT$ in the algebraic closure, then multiply by a primitive root of unity of the indicated product order. The $W_i$ part excludes the other list and the $T$ part excludes every proper subset. The surviving exponent is one and the derivative is nonzero.

The degree is at most $2^{h+1}ks(100\log Y)^{5E}\le sY^{0.01}$ for sufficiently large $X$, since $E\le B$. The multiplicative character Weil bound therefore gives an absolute off-diagonal mean $O(Y^{-0.09}+1/R)$. With the diagonal this proves $|\mathbb E_H F|^2\le d/N+o(1)$. Thus $F\ne1$ at least a quarter of the time by taking real parts. Every change preserves uniform measure on the original $x_i$, so the unshifted test fails with conditional probability at least $2^{-h-2}$.

## 5. Counting and removing the exponent bound

For each fixed multiplier supported on the prime divisors of $2AQD$, center the failure indicator over the nonzero $x_i$ for each setting modulo $s$, assigning centered value zero if any $x_i=0$. Apply the [interval second moment](pell-box.md#combining-periods-without-taking-their-full-product) to the $r$ coordinates with interval length $\lceil X\rceil$. The periods divide $\ell-1$, their pairwise lcm is at most $X$, and each $R$ is coprime to every other period. With $J$ auxiliary primes the centered sum has second moment at most $J$, and on a passing tuple is at most $-J2^{-h-2}$. Thus for this choice we count at most

$$
4^r\lceil X\rceil^r\, 2^{2h+4}/J,\qquad
J\gg_K X^{3/10}/(\varphi(8|AD|k)\log X).
$$

No prime $p\mid m$ divides $C_m$ on the retained tuples. Indeed $p>Y$ avoids $2AQD$. Writing $m=p^j m'$ with $p\nmid m'$, reduction modulo $p$ gives $\Phi_m=\Phi_{m'}^{\varphi(p^j)}$. Thus $g$ would have order $m'$ in the residue field, dividing $p-1$ or $p+1$ since Frobenius fixes or inverts $g$. This contradicts the pair exclusions. Failure to find the desired $\lambda$ therefore gives a passing tuple for some multiplier with exponents from 0 to $k-1$ at primes dividing $2AQD$. The sign is harmless since $2k\mid s$.

The number of multipliers is at most $k^{\omega(2AQD)}=\exp(O_K((\log\log X)^2))$. The parameters have polylogarithmically many choices. Including unused coordinates, the number of exponent vectors is at most $2^{\lfloor B\rfloor+t}$ by stars and bars. Divide by the number of ordered distinct prime tuples, at least $(X/(3\log X))^t$, allowing $X^{t-r}$ completions for each counted tuple. The total fraction is at most $X^{-0.3+0.0001+o(1)}$ since $t\le B/3$. The discarded tuples have fraction $O(t\sqrt X/\pi(X)+t^2 X\log X/\pi(X)^2)$ by summing $2(X/p+1)$ over possible divisors. This gives the claimed bound with room to spare.

For the Pell assertion, on our retained tuples write $m=uv$ with $u=\operatorname{rad}(m)$. If $\Omega(m)\ge3t$ then $v\ge X^t\ge u$ since every prime exceeds $\sqrt X$. For mixed supports the [trace cutoff](all-powers.md#1-a-nonsquare-cutoff) gives nonsquareness. The factor is odd and coprime to $m$ by the preceding argument. [Single prime powers](README.md) already have the required valuation for primes above 13. For **fixed** $t$, only finitely many vectors with total exponent below $3t$ occur. With fixed Pell parameters and $k=2$ the displayed count before dividing by the tuple count gives $O_t(X^{t-3/10}\log X)$ directly.

For real Lucas units use [Section 2 of the unit note](lucas-units.md) for mixed supports with $v\ge u$. In its notation $J=\varphi(u)/4<u/4$ and $T^2\ge((1+\sqrt5)/2)^{2u}$, so $2e^{16}(9/10)^{-J-1}/T^2<4^{-J}$ for large $u$. For one-prime supports use the finiteness theorem there with the fixed set empty. This proves the last square exclusion.

## 6. Ordering by the size of the index instead

For distinct primes with $p^2q\le X$, the number of indices lacking an odd prime outside the index of odd valuation in $L_{p^2q}$ is

$
O_\varepsilon(X^{207/220+\varepsilon})\qquad(\varepsilon>0).
$

The count includes squares. Unlike the two-dimensional box result, this needs good control when $p$ is small. For mixed indices the Pell factor is odd since $\Phi_{p^2q}(1)=1$ and the two homogeneous arguments reduce to 1 over 2.

Take $\theta<1/22$ positive and arbitrarily close to $1/22$. For $p\le X^\theta$ fix $p$, put $Y=X^{(1-2\theta)/2}$ and count $q\le X/p^2$. Discard $q\le Y$ at total cost $O(X^{1/2})$. As above $p\mid L_{p^2q}$ is impossible for odd $p$ since $q>p+1$. If $q\mid L_{p^2q}$ then $g$ has order $p^2$ modulo $q$, so $q\mid P_{p^2}$. This costs $O(p^2)$ choices for fixed $p$ by logarithmic size, or $O(X^{3\theta})$ in all.

It remains to count squares. Use the same auxiliary primes as above and hold $q$ fixed modulo $s$. In the four-term formula the two terms without $q$ are fixed units since $p<R$. Set **$z=pq\bmod R$**, which is uniform on nonzero residues when $q\bmod R$ is. The variable part of the test is the quadratic character of

$
\frac{\gamma^{p^2q}\zeta^{p z}-1}{\gamma^{pq}\zeta^z-1}.
$

After adjoining the identity and writing $\zeta^z=y^s$, multiply numerator and denominator inside the character instead of dividing. The degree is $s(p+1)$ and the numerator has $sp$ distinct roots of which at most $s$ are shared. Hence the absolute mean is $O(s(p+1)/\sqrt\ell+1/R)=o(1)$ by Weil, since $p\le Y^{2\theta/(1-2\theta)}$ and $2\theta/(1-2\theta)<0.1$. Absorbing the fixed unit does not change this estimate. The interval has length at least $Y^2$ after rounding up, so the same second moment gives $O((X/p^2)Y^{-3/5}\log Y)$ choices. Sum over $p$.

For $p>X^\theta$, the range $q\le X^\theta$ costs $O(X^{1/2+\theta})$. Otherwise group $p$ into intervals $(P,2P]$ starting at $P=X^\theta$, and use $q\le X/P^2$, so $X/P^2\ge X^\theta$. The exclusions $p\mid q\pm1$ and $q\mid p\pm1$ cost $O(X/P^2+P\log X)$ per interval by summing the congruence counts, restricting $q$ to at most $2P+1$ for the second. Now use Sections 3–5 with $Y=X^{\theta/2}/2$ and interval lengths $\lceil2P\rceil,\lceil X/P^2\rceil$. Both primes exceed $Y$ and the lengths exceed $Y^2$. The count is $O((X/P)X^{-3\theta/10}\log X)$. Summing gives $O(X^{1-1.3\theta}\log^2 X)$ overall. Taking $\theta$ close to $1/22$ proves the claim.

## Checks and limits

The [local checker](lucas-corners.py) compares the product over changes to the original recurrence. Run `python3 dominoes/lucas-corners.py` with assertions enabled. It checked 2,828 vector systems and 3,240 identities including 936 proper subgroup cases in Section 4. It does not verify the analytic estimates. The Lucas density argument, the cutoff, and the Galois criterion are separate dependencies. None of the asymptotic results supplies a practical threshold for $X$.
