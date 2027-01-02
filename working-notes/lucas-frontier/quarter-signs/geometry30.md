# Angular exclusion with no arithmetic correction test

[Previous method](geometry29.md) · [Exact square](audit27.md) · [Lean reduction](CorrectionGeo30.lean)

**Paper theorem.** Let $(P,Q)$ be admissible, $P^2<4Q$ and $Q\not\equiv2\pmod4$. Put $x=\pi^{-1}\arccos(|P|/(2\sqrt Q))$. Every row allows the indicated centers simultaneously.

| Coefficients | Centers $j/h$ | Reference $B_0$ |
|---|---|---|
| $4\mid Q$ | $0/1,\ 1/2$ | $1$ |
| $P$ even | $0/1,\ 1/2$ | $-\epsilon s$, $\epsilon=\pm1$ agreeing with $Q$ modulo four |
| Both odd, $Q\equiv1\bmod4$ | $1/3$ | $1-s$ |
| Both odd, $Q\equiv3\bmod4$ | $1/6$ | $s-3$ |

For **every fixed $\delta>0$ and every sufficiently large $n$**, if any indicated center satisfies
$$
 n^{-1+\delta}\le |x-j/h|\le n^{-1/3-\delta},
$$
there is a primitive prime of odd multiplicity at $n$. The cutoff is uniform in both coefficients. The same conclusion holds from the upper bound alone if the open interval between the center and $x$ contains a primitive label $a/n$, meaning $(a,n)=1$. The lower bound guarantees such a label by inclusion-exclusion, since every interval of $4^{\omega(n)}+1=n^{o(1)}$ consecutive integers contains a unit modulo $n$. **No test of a returning prime is needed.**

For instance, for any $0<\delta<2/3$ and all sufficiently large $n$, the assertion holds for all admissible pairs with $P$ even or $4\mid Q$ throughout
$$
 n^{2/3+\delta}P^2\le Q\le n^{2-\delta}P^2.
$$
Use $1/2-x=\pi^{-1}\arcsin(|P|/(2\sqrt Q))$ and absorb absolute constants by halving the resulting exponent slack. The other endpoint works in the same way when
$$
 n^{-2+\delta}\le (4Q-P^2)/Q\le n^{-2/3-\delta},
$$
using $x=\pi^{-1}\arcsin(\sqrt{(4Q-P^2)/(4Q)})$. Near either interior center, $|x-j/h|$ is comparable to $|P^2/Q-c|$ with $c=1$ or $3$ respectively, by the nonzero derivative there.

## Local signs

Let $\zeta=\exp(2\pi i/n)$, $s=2+\zeta+\zeta^{-1}$, $K=\mathbb Q(s)$, $B=P^2-Qs$, $A=N_{K/\mathbb Q}(B)$, $t=(|A|,n)$. Suppose the witness fails. The [exact criterion](audit27.md) gives $|A|=ty^2$, $(y,n)=1$, $y$ odd, with each index prime occurring in $A$ at most once. At any prime $p\mid A$ the residue of $s$ is $P^2/Q$, since $p\nmid Q$. The ring $\mathbb Z[s]$ is the full integer ring, so this singles out one prime ideal of residue degree one, with valuation $v_p(A)$.

At $\ell\mid t$, the reduction $\lambda$ of $\zeta$ in a full cyclotomic residue field has order $M=n/\ell^{v_\ell(n)}$. Its trace is rational, hence $M\mid\ell-1$ or $M\mid\ell+1$. There is at most one such $\ell$. If $\ell<q$ both occur then $q\le\ell+1$ forces $\ell=2,q=3$. Applying the bounds at both forces $n\le12$. Thus $t=1$ or a prime.

Set $b=8h$. For positive $r\equiv1\bmod b$, $(r,n)=1$, put
$$
 U(r)=\zeta^{(1-r)/2}(1-\zeta^r)/(1-\zeta).
$$
Let $F(r)$ be the product of the signs of $\sin(\pi ra/n)$ over the labels crossed between $x$ and $j/h$. Pair the unit $U(r)$ with $B/B_0$ by quadratic Hilbert reciprocity. The real sign product is $F(r)$ or $F(r)$ times $N(U(r))$, since the negative set is the interval or its complement. The constant sign of $B_0$ in the first two rows allows **either** endpoint. At odd primes outside $t$, $B$ has even valuation. At zeros of $B_0$ the reduction of $\zeta$ has order dividing $2,3,6$ respectively for $- \epsilon s,1-s,s-3$. Unless the reduction is one, $U(r)$ reduces to one there by the chosen progression. If it is one, $U(r)$ reduces to $r$.

### The dyadic place, including $t=2$

The congruence $B\equiv B_0\bmod4$ holds in every row. At a dyadic place with normalized valuation $v$ and $e=v(2)$, if $B$ is a unit then $B/B_0\equiv1\bmod4$ and the quadratic extension is unramified or trivial. Thus the pairing with a unit is trivial. Otherwise $t=2$, $v(B)=v(B_0)=1$ and $v(B/B_0-1)\ge2e-1$. Now $M$ is 1 or 3, so $n>30$ implies $v_2(n)\ge4$. In particular $e\ge2$ since the full cyclotomic field has dyadic ramification index at least $2^{v_2(n)-1}$ and relative degree two.

In this last case $v(U(r)-1)\ge2$. To see this put $\eta=\zeta+\zeta^{-1}$, $k=(r-1)/2$ and write $U(r)=1+\sum_{i=1}^k T_i(\eta)$ with $T_i(Z+Z^{-1})=Z^i+Z^{-i}$. When $M=1$, $\eta$ reduces to zero. Modulo $(2,X^2)$ the recurrence for $T_i(X)$ gives $X$ at odd indices and zero at even ones. The linear terms cancel since $4\mid k$. When $M=3$, $\eta$ reduces to one and $P,Q$ must both be odd since $s$ reduces to one and $B$ vanishes. Hence $3\mid h$. In characteristic two, $Z^{-k}(1-Z^r)/(1-Z)$ has value one and derivative zero at a primitive cube root since $6\mid k$ and $r\equiv1\bmod 6$. The derivative of $Z+Z^{-1}$ there is nonzero. Thus $U(r)-1$ as a polynomial in $\eta$ belongs to $(2,(\eta-1)^2)$, as required.

Write $B/B_0=1+D$ and $U(r)=1+E$. Since $v(DE)>2e$, Hensel gives $z-(DE/4)z^2=1$ near one. With $w=Ez/2$ the norm form $(1+w)^2-(1+D)w^2=1+E$ proves triviality of the symbol.

### The remaining sign

If $\Phi_n(1)=1$, no prime reduces $\zeta$ to one and $N(U(r))=1$ by the [norm computation](geometry29.md#one-exponent-for-every-ordinary-square-in-the-table). Indeed the sine denominator product $T$ there satisfies $T^2=(-1)^{\varphi(n)/2}\Phi_n(1)$ and $N(U(r))=\sigma_r(T)/T$, with $\sigma_r(\zeta_{2n})=\zeta_{2n}^r$. Consequently $F(r)=1$ unless $t$ is odd prime, in which case
$$
 F(r)=\chi_\ell\!\left(\lambda^{(1-r)/2}(1-\lambda^r)/(1-\lambda)\right). \tag{1}
$$
Here $\chi_\ell$ denotes the quadratic character on $\mathbb F_\ell$ and the argument belongs to that field even if $\lambda$ does not.

If $\Phi_n(1)\ne1$, then $n$ is a prime power. For a power of two $T^2=2$ and $r\equiv1\bmod8$ gives $F(r)=1$. For an odd prime power $\ell^a$ the possible odd-place factor at $\ell$ is $1$ or $\chi_\ell(r)$, allowing a zero in either $B$ or $B_0$. The same two options hold for the norm by cyclicity of the units modulo $\ell^a$. Thus either $F(r)=1$ throughout or the [Burgess argument](geometry29.md#one-exponent-for-every-ordinary-square-in-the-table) gives $F(r)=-1$ for some $r\ll n^{7/24}$. This uses the actual progression $1\bmod 8h$. A negative sign requires $rm>n$ where $m=\max|ha-jn|$ over crossed labels, because the first sine zero is at scaled offset at least $n/r$.

## A character estimate for a large return

Here $t=\ell$ is odd, $\Phi_n(1)=1$, $M>2$. Let $T_\ell$ be $\mathbb F_\ell^\times$ in the split case, and the norm-one subgroup of $\mathbb F_{\ell^2}^\times$ in the nonsplit case. For $z\in T_\ell$ set
$$
 g(z)=(z-\lambda/z)/(1-\lambda).
$$
This is rational over $\mathbb F_\ell$ on the torus since in the nonsplit case both $z$ and $\lambda$ are inverted by Frobenius. Extend $\chi_\ell$ by zero. **For every complex multiplicative character $\psi$ of $T_\ell$**,
$$
 \left|\sum_{z\in T_\ell}\psi(z)\chi_\ell(g(z))\right|\le3\sqrt\ell+1. \tag{2}
$$

Here are details justifying the use of the Weil bound in both cases. A nonprincipal polynomial Dirichlet character $\Theta$ modulo a squarefree polynomial of degree $d$ over $\mathbb F_\ell$ satisfies
$$
 \left|\sum_{x\in\mathbb F_\ell}\Theta(X+x)\right|\le(d-1)\sqrt\ell.
$$
This is the degree-one coefficient of its $L$-polynomial, of degree at most $d-1$. The function-field Riemann hypothesis bounds the absolute values of the reciprocal roots by $\sqrt\ell$, including trivial and imprimitive factors of absolute value one. See e.g. M. Rosen, *Number Theory in Function Fields*, on Dirichlet $L$-functions and the Riemann hypothesis for function fields.

In the split case the summand at $z=x$ is, up to a constant of modulus one, $(\psi\chi_\ell)(x)\chi_\ell(x^2-\lambda)$. Use the character at $X$ and the quadratic character of the algebra norm modulo $X^2-\lambda$. These factors are coprime and the latter character is nontrivial. A character extended by zero on nonunits accounts for the omitted $x=0$ even when the first character is trivial.

In the nonsplit case choose nonzero $u$ with $u^\ell=-u$. Write $z=(x+u)/(x-u)$ over $x\in\mathbb F_\ell$, omitting only $z=1$. Then
$$
 g(z)=J(x)/(x^2-u^2),\qquad J(x)=x^2+2u(1+\lambda)x/(1-\lambda)+u^2.
$$
The polynomial $J$ is defined over $\mathbb F_\ell$, has nonzero discriminant $16u^2\lambda/(1-\lambda)^2$, and does not vanish at $\pm u$. On the factor $X^2-u^2$ use the character $v\mapsto\psi(v/v^\ell)\chi_\ell(Nv)$ under $X\mapsto u$. On the coprime factor $J(-X)$ use the quadratic character of the algebra norm. At $X+x$ this latter norm is $J(x)$. The second character is nontrivial whether the algebra splits or is a field, by surjectivity of its norm on units. This gives a nonprincipal modulus of degree four. Adding the omitted point proves (2).

For any coset of a subgroup of $T_\ell$, every Fourier coefficient sum over that coset has the same bound by character extension and averaging over the annihilator. Hence for any $z_0,v\in T_\ell$ and consecutive interval $I$ of length at most the order of $v$,
$$
 \left|\sum_{i\in I}\chi_\ell(g(z_0v^i))\right|\ll\sqrt\ell\,\log(2\ell).
$$
Indeed Fourier completion on the cyclic subgroup costs $O(\log(2\ell))$ by summing the geometric progression bounds for the interval.

## Removing the correction period

Fix $\rho>0$ small and put $Y=n^{1/3+\rho}$. Suppose first that $M>Y$. For $r=1+bk$ and $1\le k\le N=\lfloor Y/(4b)\rfloor$, the argument in (1) is $g(\lambda^{-bk/2})$. Here $r<\ell$ for sufficiently large $n$ since $\ell\ge M-1$. Sieve $(r,M)=1$ by inclusion-exclusion. Each squarefree $d\mid M$ coprime to $b$ restricts $k$ to one class modulo $d$, of length at most $\lceil N/d\rceil$. In that class the group step has order $M/(M,bd/2)\ge2M/(bd)$, sufficient for completion since $d\mid M$ and the order is integral. Other divisors give no terms. The absolute sieved sum is therefore
$$
 \ll 2^{\omega(M)}\sqrt\ell\log(2\ell).
$$
The count is at least $N\,2^{-\omega(M)}-2^{\omega(M)}$. Since $\ell\le n/M<n^{2/3-\rho}$, the sum is $o(1)$ times the count. In particular a negative sign occurs at some allowed $r\le Y$. This rules out even an empty interval in this case.

When $1<M\le Y$, every permitted $r$ has a positive representative $r'\le2bM$ modulo $bM$ still coprime to $n$. Take the least positive representative, adding $bM$ if necessary to avoid $\ell$. The sign in (1) depends only on this residue. Thus if any negative sign occurs, one occurs at $r'\le2bY$. This also handles $M=2$.

In conclusion, either a negative sign occurs by $O(n^{1/3+\rho})$, or $F(r)=1$ for every $r\equiv1\bmod b$ coprime to $n$. In the first case $m\gg n^{2/3-\rho}$. In the second case, if there is at least one crossing, apply the [two-denominator argument](geometry29.md#a-stronger-bound-from-two-nearby-rational-thresholds) with no correction modulus. Its proof needs only the even sign for every permitted $r$, and works with $H=8h^2(4^{\omega(n)}+1)$ to accommodate the progression. It gives $m\ge n^{2/3-o(1)}$. Since $m<hn|x-j/h|$, taking $\rho<\delta$ proves the theorem.

[CorrectionGeo30.lean](CorrectionGeo30.lean) verifies the short representative statement and the conditional passage from local periodicity, a negative sign for long periods, and the earlier parity inequalities to the alternative $n\le Lm$ or $n<4096H^7$ or $n^2\le64(Hm)^3$. Here one may take $L=\lceil2bY\rceil$. The analytic estimate, reciprocity, and conversion of signs to switch parity are paper arguments.

## Further consequences and limits

If $P^2>4Q$ and $P$ is even or $4\mid Q$, the signs of $B$ and $B_0$ are each constant across the real embeddings. In the large-return case $M>n^{1/3+\rho}$, these give real sign product one since $\Phi_n(1)=1$. This contradicts the same character estimate. Thus for every fixed $\rho>0$ and sufficiently large $n$, **all such real pairs with this large return have a witness**.

For even $Q$ of either even residue class and negative discriminant, take any $d>1$ dividing $n/\operatorname{rad}(n)$ and put $m_0=n/d$. The sampled pair $(V_d,Q^d)$ is admissible, has negative discriminant $\Delta U_d^2$ and second coefficient divisible by four. Its angle equals the distance of $dx$ from the nearest integer. Therefore the theorem applies when that angle or its distance from $1/2$ belongs to $[m_0^{-1+\delta},m_0^{-1/3-\delta}]$ and $m_0$ is sufficiently large. The [power transfer](PowerDescent.lean) returns the witness to $n$ since every prime of $d$ divides $m_0$. This gives neighborhoods of many rational angles even when $Q\equiv2\bmod4$.

Outside these ranges there is no general contradiction here. In particular an interval with no primitive label is still possible for small or absent corrections. For a fixed coefficient ratio apart from the centers, the intervals shrink as $n$ increases.

## The missing dyadic row has an explicit sign

There is an exact replacement for the sign equation when $Q\equiv2\bmod4$. Here $P$ is odd and $B\equiv1+2s\bmod4$, so use $B_*=1+2s=(1+2\zeta)(1+2\zeta^{-1})$. This reference is totally positive and a dyadic unit. It is the layer factor for the **fixed** pair $(1,-2)$. For any positive odd $r$ prime to $n$ write
$$
 W=|\Phi_n(-2)|,\qquad
 J_n(r)=\left(\frac{(-2)^{(1-r)/2}(1+2^r)/3}{W}\right),
$$
where the numerator is evaluated by integer division by three **before** reducing modulo $W$ and negative powers use modular inverses. At failure the product of signs of $U(r)$ where $B$ is negative is exactly $J_n(r)$ times the following factor. It is one at $t=1$, the right side of (1) for $t=\ell$ and $M>1$, and $\chi_\ell(r)$ at $M=1$. The case $t=2$ is impossible here. Indeed apply reciprocity to $B/B_*$ and $U(r)$. The norm of $B_*$ is $W$ by reciprocity of the cyclotomic polynomial. At any odd prime dividing $B_*$ the reduction of $\zeta$ is $-2$ or its inverse. The symmetric Laurent polynomial $U(r)$ has the same reduction at both, including at three by its geometric-sum expression. Combining the residue symbols with their valuations gives precisely $J_n(r)$. This also works at shared primes since local exponents add modulo two.

For $4\nmid n$ one can compute this sign without constructing $W$. Let $m$ be the odd part of $n$, $u=r^{-1}\bmod m$, and let $C(a)$ count, modulo two, the integers $1\le i\le(a\bmod m)$ with $(i,m)=m/\operatorname{rad}(m)$. Then
$$
 J_n(r)=(-1)^{C(2)+C(2u)+[2\mid n](C(1)+C(u)+\lfloor r/2\rfloor[\text{$m$ squarefree}])}.
$$
To verify the formula, use the dyadic pairing of $B_*$ with $U(r)$, whose product is $J_n(r)$ by reciprocity and positivity. Write $\zeta=z$ or $-z$ with $z$ primitive of order $m$, and $\eta=z+z^{-1}$. In the unramified dyadic rings set $L(v)=(\sigma v-v^2)/(2v^2)\bmod2$ for Frobenius $\sigma$. The [unit Hilbert formula](trace-screen.md) gives exponent $\operatorname{Tr}_{K/\mathbb Q}(\eta^2 L(U(r)))$ modulo two. Indeed after removing squares write the second unit as $1+2b$ so that $L=b^2$, and square inside the residue trace. This trace equals the full cyclotomic trace with multiplier $z^2$ in place of $\eta^2$. The digit is additive with $L(z)=0$, $L(-1)=1$, $L(1-z)=z/(1-z)$ and $L(1+z)=L(1-z^2)+L(1-z)$. For $T(a)=\operatorname{Tr}_{\mathbb Q(z)/\mathbb Q}(z^a/(1-z))$, the difference $T(a+1)-T(a)$ is minus the Ramanujan sum $c_m(a)$, odd precisely at the indicated gcd. Thus the two terms from $1-z^r$ and $1-z$ contribute $T(1+2u)+T(3)\equiv C(2u)+C(2)$. For $-z$ the two additional terms give $C(1)+C(u)$ and the monomial sign contributes $\lfloor r/2\rfloor c_m(2)$. This proves the formula. Controlling the resulting varying sign uniformly is still open in this argument.

## Independent checks

[geometry30.py](geometry30.py) verifies $U(1+2k)=g(\lambda^{-k})$ directly as a Laurent sum in split and nonsplit quadratic algebras. Across odd primes through 251 and groups of order greater than two it checked 977,640 split and 1,001,852 nonsplit identities. It also checked as many complex Fourier coefficients numerically, with maximum magnitude divided by $\sqrt\ell$ of 2 in either group. [dyadic30.py](dyadic30.py) compares the Jacobi expression against the unramified trace formula for $31\le n\le400$, $4\nmid n$, and all reduced odd residues modulo $2n$. All 48,386 comparisons agreed, including 23,855 negative signs. These checks test the formulas, with no effect on the asymptotic proof.

