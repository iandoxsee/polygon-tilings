# Two cubic witnesses reduce the period from six to three

[Class rank bound](minus-rank.md) · [Normalization](individual-collapse.md) · [Checker](audit-cubic-witness.py) · [Output](audit-cubic-witness.txt)

**Claim.** Let $p=277$ or $349$, $s=1,-1$ at $p,2p$ respectively. Assume an admissible Lucas pair with $Q\not\equiv2\pmod4$ has no odd-multiplicity primitive divisor off the discriminant at this index. Put $K=\mathbb Q(\zeta_p)^+$, $\eta_i=\zeta_p^i+\zeta_p^{-i}$ and $B_i=P^2-Q(2+s\eta_i)$. Take $\lambda_i=1$ for $PQ$ even, and $\lambda_i=1+c\eta_i$ with $c=\pm1$ congruent to $sQ$ modulo four otherwise. Then
$$
   (B_i/\lambda_i)/(B_j/\lambda_j)\in K^{\times2}
   \quad\text{if }i/j\text{ is a cube modulo }p .
$$
In particular a pair of orbits of size $(p-1)/12$ can be chosen inside a single cubic coset. There is no coefficient bound. The argument is on paper with finite data checked in Python.

## 1. The space and the preliminary period

Write $V$ for the binary space of classes in $K^\times/K^{\times2}$ giving extensions unramified at all finite places, allowing ramification at real places. Its dimension is the narrow binary class rank by class field theory. By [the minus rank bound](minus-rank.md#2-why-the-narrow-group-is-controlled), $\dim V\le4$ in both cases. The checker evaluates the determinant in that bound by exact integer elimination, obtaining $16$ modulo $32$ both times.

Let $g$ be the primitive root in the table below and $\sigma$ the action of $g$ on $K$. Its order is $d=(p-1)/2=6m$ with $m=23,29$ respectively. Since $|\operatorname{GL}_4(\mathbb F_2)|=20160$ is prime to $m$, $\sigma^6$ acts trivially on $V$.

Also $V^{\langle\sigma\rangle}=0$. A nonzero fixed class would define a quadratic extension $L/K$ Galois over $\mathbb Q$. The order-two kernel is central, and the quotient is cyclic, so $L/\mathbb Q$ is abelian. The inertia at $p$ has order $d$ since $K/\mathbb Q$ is totally ramified there and $L/K$ is unramified. Its fixed field would be quadratic over $\mathbb Q$ and unramified at all finite primes, an impossibility.

At failure the [normalized classes](individual-collapse.md) are
$$
 U_i=B_i/(\delta\lambda_i(-\pi_i)^e),\qquad \pi_i=2-\eta_i .
$$
Here $e$ is the common valuation parity above $p$ and $\delta=1$ for $4\mid Q$, $\delta\equiv-sQ\pmod4$ for even $P$, $\delta=-1$ otherwise, with $\delta\in\{1,-1\}$. Only the initial local argument of the linked note is needed. All $U_i$ have even finite valuations and are units congruent to squares modulo four at two. Thus their classes belong to $V$. They are permuted by $\sigma$ and $\pi_i/\pi_j$ is a square by the sine quotient identity. In particular the claimed square relation already holds for $j=g^6i$.

## 2. Explicit unramified classes

Let $T_j=\sum_{a\in g^j(\mathbb F_p^\times)^3}\zeta_p^a$, with $j$ modulo three. These real periods lie in the cubic subfield. The table gives an element $b$, the polynomial $\prod_{j=0}^2(X-\sigma^jb)$, a square root of $b$ modulo four, and a split prime with a primitive $p$th root $z$ in its residue field.

| $p$ | $g$ | $b$ | polynomial | root mod 4 | $\ell$ | $z$ |
|---|---|---|---|---|---|---|
|277|5|$29-4T_0$|$X^3-91X^2+1283X-13^2$|$1$|1109|16|
|349|2|$9+T_0$|$X^3-26X^2+109X-11^2$|$1+T_2$|3491|1024|

The polynomial and congruence follow by cyclic convolution modulo $X^p-1$ and reduction by $1+X+\dots+X^{p-1}$. In each row the norm is $r^2$ for an odd prime $r$ and the linear coefficient is prime to $r$. Thus at any prime over $r$ at most one conjugate has positive valuation, and its valuation equals that of $r^2$. All other finite valuations are zero away from $r$. The dyadic congruence shows $[b]\in V$.

Substitution $\zeta_p\mapsto z$ gives conjugate values $(598,314,288)$ and $(768,2423,326)$ respectively, each with character pattern $(+,-,-)$. Localizing $V$ at all primes over $\ell$ gives a linear map into binary vectors of local square classes, one bit per prime since valuations are even and $\ell$ odd. Modulo the subspace of constant vectors its rank is at least two. Indeed $b$ and $\sigma b$ give distinct nonzero patterns even modulo constants, as seen already in three cyclically consecutive coordinates. Hence the inverse image $W$ of the constant vectors is Galois stable and has dimension at most two.

## 3. The Lucas classes lie in the smaller space

Set $t_j=z^{g^j}+z^{-g^j}$ in $\mathbb F_\ell$, and $x=s(P^2/Q-2)$ reduced modulo $\ell$, taking $x=\infty$ when $\ell\mid Q$. For $\lambda_i=1$ use $F_j=x-t_j$. For $\lambda_i=1+c\eta_i$ put $v=-c$ and use $F_j=(x-t_j)(v-t_j)$. Replace $x-t_j$ by 1 at infinity. These represent $B_{g^j}\lambda_{g^j}$ up to a common nonzero scalar, including at infinity by coprimality. The period-six relation requires
$$
    \chi_\ell(F_j F_{j+6})\ne -1\qquad (j\bmod d).
$$
Zeros impose no condition. The checker enumerates all $\ell+1$ choices in each row and finds exactly $\{\infty,2,-2\}$ for the first test, and $\{v\}$ for the second.

At these survivors all factors are nonzero and have the same character. For $\pm2$ this follows from $2+t_j$ being a square and all ratios of $2-t_j$ being squares. For $x=v$ the factors are squares directly. Since the remaining corrections $\delta(-\pi_i)^e$ have common character, each $U_i$ is a unit with constant character over all places above $\ell$. Hence $[U_i]\in W$. The action on $W$ has no fixed nonzero vector by §1. If $W\ne0$, it has dimension two and the action cycles its three nonzero vectors. In either case $\sigma^3$ acts trivially on $W$, proving the claim.

Run `python3 -B audit-cubic-witness.py` with assertions enabled to reproduce the finite checks. The class field and Lucas reductions are separate mathematical inputs.

## 4. Stronger conclusion by descent to the cubic field

In fact **each $U_i$ is a square** for both conductors, under the same failure hypothesis. Let $F$ be the cubic subfield. Every class in $V$ fixed by $\sigma^3$ comes by restriction from a class of $F$ unramified at all finite places. For a nonzero fixed class, write $L/K$ for its quadratic extension. Then $L/F$ is abelian by the same central extension argument as in §1. The inertia over $p$ maps isomorphically onto $\operatorname{Gal}(K/F)$ since $K/F$ is totally ramified there and $L/K$ is unramified. Thus the fixed field of inertia is a quadratic extension of $F$, unramified at every finite place, whose compositum with $K$ is $L$.

The narrow binary class rank of $F$ is at most two by the finite certificate below. Consequently the fixed space has dimension at most two. Both $[b]$ and $[\sigma b]$ are in it, and localization modulo constants separates these two independent classes. Thus the fixed space meets $W$ trivially. By §3 all $[U_i]$ lie in this intersection.

### Certificate for the cubic rank

The periods form an integral basis. Their trace discriminant is $p^2$ by convolution, and $p$ is tamely totally ramified in $F$, so $p^2$ already divides the field discriminant. Minkowski's bound gives an integral ideal of norm at most $2p/9$ in each ordinary class. Below this bound only split primes are needed as generators since inert primes are principal. A prime $q$ splits precisely when $q^{(p-1)/3}\equiv1\pmod p$.

To generate the narrow class group modulo doubles, take the three primes over each such $q$ and add three real sign generators. Indeed the kernel of the map to ordinary classes is the image of the real signs by weak approximation. Each element with ideal supported on these primes gives a relation comprising its valuation parities and sign bits. The following table gives the verified ranks.

| $p$ | split primes in range | generators | independent relations |
|---|---|---:|---:|
|277|2, 13, 19, 37, 41, 59, 61|24|22|
|349|11, 17, 31, 37, 41, 47, 53, 61, 67|30|28|

The checker uses $-1$, the indicated rational primes and the listed triples $(t,u,v)$ in its variable `samples`, interpreted as $t+uT_0+vT_1$. For each split prime it enumerates the three homomorphisms to the residue field by the multiplication table, including at two. For every sample the exact norm accounts for all valuations. If only one evaluation vanishes, its valuation is the whole norm exponent. At several zeros the checker requires that the norm exponent equal the zero count. For the signs, write $T_0^2=AT_0+BT_1+CT_2$ and use $T_0+T_1+T_2=-1$ to express $T_1$ in terms of $T_0$. Isolate the three real values of $T_0$ using the cubic in §2, checking the signs by rational interval bounds. Binary elimination verifies independence. No class group database or heuristic is used.
