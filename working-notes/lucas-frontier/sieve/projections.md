# How often can every unit of a smaller field pass?

**Proof draft for review.** Fix an odd squarefree composite $h$ and write $D=\varphi(h)/2$. For each prime $q>h$ allow the coefficients to change. We ask whether **some** coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$, $P^2<4Q$ can fail at $hq$ or $2hq$. Failure means that in
$$
 U_0=0,\quad U_1=1,\quad U_{n+2}=P U_{n+1}-Q U_n
$$
no prime outside the discriminant first occurs to odd order at the indicated index.

By the [squarefree argument](sqfree.md), failure requires $q\equiv 2h\pm1\bmod 4h$. In the plus class the relative upper density of possible failures is zero. In the minus class it is at most
$$
 \boxed{\min\left(1,\ D\left\lfloor (D+1)^2/4\right\rfloor\,2^{2-D}\right)}. \tag{1}
$$
Count primes up to $X$ within the indicated progression, taking the limit superior as $X\to\infty$ **with $h$ fixed**. The bound then tends to zero as $h$ tends to infinity. There is no uniform estimate here on how large $X$ must be. The order of the quantifiers matters. With the coefficients fixed, the returning prime already has to divide $U_h$ or $U_{2h}$.

**The limit of the method.** In the minus class a positive proportion of primes, at least $2^{2-D}$, pass the entire projected test for some cutoff and some choice of prime above $q$. The cutoff and prime can be realized by actual coefficients. This assertion concerns the necessary equations in §1. It says nothing about whether the remaining valuations are even.

![At h equal to 105 the exact count of passing characters is 3456 out of over four million](projections.svg)

For $h=105$ the fraction in (1) is $3744/4194304$, less than $0.09\%$. Using the [exact character count](projcount.md) sharpens this to $27/32768$ for the projected tests. Two facts make this possible. Removing multiples of $q$ leaves two intervals with endpoints shared by **all** units. As $q$ varies, its quadratic characters on these units take exponentially many different values. This uses the full unit group, so even a large deficiency in the signs of circular units is harmless here.

## 1. Project the comparison once for every unit

Write $N=hq$, $\xi_t=\zeta_t+\zeta_t^{-1}$ for compatible primitive roots, $K_t=\mathbb Q(\xi_t)$ and $K=K_h$. List the $D$ embeddings of $K$ in increasing order of $0<j<h/2$ prime to $h$. For a unit $u$ of $K$ let $S_i(u)$ be the product of its first $i$ signs, starting with $S_0=1$. Write $R_t=5-2\xi_t$ and define
$$
 J(u)=\prod_{\mathfrak l\mid R_h}
 \left(\frac{u}{\mathfrak l}\right)^{v_{\mathfrak l}(R_h)}
$$
using residue field quadratic characters. This is a fixed character of the unit group.

**Necessary equation.** There are a prime $\mathfrak q$ of $K$ over $q$ and two indices $0\le a,b\le D$ such that simultaneously
$$
 \left(\frac{u}{\mathfrak q}\right)=J(u) S_a(u) S_b(u)
 \qquad (u\in\mathcal O_K^\times). \tag{2}
$$

Here are details since the quantifier over units is essential. By [the discriminant proof, §§1–2](sqfree.md), the absolute norm of
$B=P^2-2Q\mp Q\xi_N$ is $q$ times a square, with minus for $hq$ and plus for $2hq$. At every odd prime of its norm the value of $\xi_N$ is prescribed in the prime field since the prime does not divide $Q$. As $\mathcal O_{K_N}=\mathbb Z[\xi_N]$, there is exactly one prime ideal above it dividing $B$, of degree one. Thus only the place above $q$ has odd valuation. Restrict this place to $\mathfrak q$.

Apply [Hilbert reciprocity](comparison.md#2-choose-a-reference-to-handle-two) to $(B/R_N,u)$ over $K_N$. At two the quotient is 1 modulo 4 and every unit is a norm from the associated split or unramified extension. At odd places the second entry is a unit. This is why we can use arbitrary units. The contribution of $R_N$ against $u$ equals that of its relative norm by the residue degree formula. This totally positive norm is $1-2\operatorname{Tr}_{K_N/K}\xi_N\bmod4$. Summing all lifts of 1 modulo $h$ and omitting the one divisible by $q$ gives trace $-\xi_h$, since $q\equiv\pm1\bmod h$. Hence the norm agrees with $R_h$ modulo 4. Applying reciprocity to their totally positive quotient gives exactly $J(u)$.

At infinity the negative values of $B$ give a prefix through some $0\le k<N/2$, or the complementary suffix. The full product of signs of $u$ upstairs is 1 because $[K_N:K]=q-1$ is even. In the prefix first include all $j\le k$ prime to $h$. The signs are periodic modulo $h$ and invariant under reflection. Complete periods cancel in pairs, leaving a prefix through $\min(y,h-1-y)$ with $y=k\bmod h$. Remove $j=qi$. Their signs are precisely those at $i$ because $q\equiv\pm1\bmod h$. They give the second prefix through $\lfloor k/q\rfloor$. Take $a,b$ to be the numbers of places in these prefixes. This proves (2).

## 2. Two characters fixed by the progression

From now on take $q\equiv2h-1\bmod4h$. Thus $q\equiv1\bmod4$ and $q\equiv-1\bmod h$. For $u=-1$ the left side of (2) is 1 and $J(-1)=-1$ since the norm $\Phi_h(2)$ is 3 modulo 4 (its linear coefficient is $-\mu(h)$). Hence $a,b$ have opposite parities. There are $\lfloor(D+1)^2/4\rfloor$ such unordered pairs.

The second unit is $\delta=4-\xi_h^2$. It is totally positive and a unit since its norm is $\Phi_h(1)=1$, by pairing factors $1-\zeta_h^{2j}$ with their conjugates. Here we use composite squarefree $h$. At primes dividing $R_h$ it reduces to $-9/4$, nonzero because $3\nmid 2^h-1$. Thus $J(\delta)=-1$. At $\mathfrak q$ the polynomial $X^2-\xi_h X+1$ has roots of order $h$ interchanged by Frobenius, so $-\delta$ is a nonsquare. As $-1$ is a square, (2) agrees on $\delta$ for every pair.

## 3. Count prime ideals first

Let $F=\mathbb Q(\zeta_{4h})=K(i,\sqrt\delta)$. Indeed $i\sqrt\delta$ recovers the difference of the two roots in §2. The degree over $K$ is four, so $-1,\delta$ are independent squareclasses. Dirichlet's unit theorem gives dimension $D$ for the units modulo squares, including torsion. A unit square in $K$ has a unit square root. Consequently adjoining the square roots of a basis gives an abelian extension of $K$ with group the full character group of order $2^D$, by elementary Kummer theory.

Outside the dyadic places Frobenius on these square roots is exactly the residue character. On $F$ we prescribe the automorphism raising $\zeta_{4h}$ to power $2h-1$. For a degree-one prime ideal this is exactly our progression. Its action on $\sqrt{-1}$ and $\sqrt\delta$ is respectively positive and negative. By the Chebotarev density theorem over $K$, the $2^{D-2}$ extensions of this prescription occur equally often among prime ideals with the given restriction. Prime ideals of higher residue degree contribute $O_h(\sqrt X)$ up to norm $X$, so discarding them does not change the relative densities.

For a fixed pair of opposite parities, (2) specifies one of these characters by §2. Taking a union over pairs bounds the proportion of passing prime ideals. Every rational prime in this class splits completely in $K$, and a passing rational prime needs only one of its $D$ primes to pass. Multiplying the upper bound by $D$ proves (1). Conversely $a=1,b=0$ comes from $k=1$. Even if every passing rational prime supplied all $D$ passing ideals, the relative lower density of primes passing this one test would still be at least $2^{2-D}$.

In the plus progression the [additional test in §3](sqfree.md#3-testing-more-integers) forbids every prime $\ell\equiv3\bmod4$ outside $h$ from dividing $q-1$. For a finite list of these primes the prime number theorem in arithmetic progressions and CRT leave proportion $\prod_\ell(1-1/(\ell-1))$. These bounds tend to zero by divergence of the reciprocal sum of primes in that class.

## 4. Realizing the surviving local data

For a passing prime ideal in §3 take $t$ to be the reduction of $\xi_N$ there, meaning at the unique place of $K_N$ over it. Indeed the extension at $q$ is totally ramified of degree $q-1$, since adjoining $\zeta_q$ to the unramified local field containing $\zeta_h$ gives ramification index $q-1$ and complex conjugation acts nontrivially on $\zeta_h$. The reduction has the form $z+z^{-1}$ for $z$ of order $h$, so $2\pm t\ne0$. Choose $P$ a large prime different from $q$ and require $Q\equiv P^2/(2\pm t)\bmod q$, with plus for $hq$. Impose also $Q\equiv2\bmod4$.

At the chosen place the valuation of $B$ is exactly one. In the full cyclotomic field write $\zeta_N=z_0 w$ with $z_0$ of order $h$ and $w$ of order $q$. Then
$$
 \xi_N-(z_0+z_0^{-1})=(w-1)(z_0-z_0^{-1}/w).
$$
The first factor is a uniformizer and the second a unit. The constant part of $B$ obtained by replacing $\xi_N$ with $z_0+z_0^{-1}$ vanishes modulo $q$ in the unramified subfield. This proves the valuation claim.

To put the cut just after the first position, take $P^2/Q$ in the open interval between $2\pm2\cos(2\pi/N)$ and $2\pm2\cos(4\pi/N)$ with the same choice of sign. The resulting interval for $Q$ has length a positive constant times $P^2$ at fixed $N$. Our progression modulo $4q$ contains consecutive choices in this interval for large $P$, and we can avoid multiples of $P$. This supplies coprime coefficients for either index separately. We have imposed **no condition on the other odd valuations** of $B$.

## 5. Checks and dependencies

[The check](projections.py) evaluates the two-prefix formula at 100,002 cutoffs using the units $E_r(\zeta_t)$ for all $t\mid h$, $t>1$. It reports their signature rank modulo constants and the actual number of sums on those tests. The last column of the [output](projections.txt) separately evaluates (1) before capping at one. These finite ranks are not used by §3.

~~~sh
python3 -B projections.py | diff - projections.txt
~~~

The standard inputs are Dirichlet's unit theorem, the quadratic case of Kummer theory, Chebotarev for prime ideals and quadratic Hilbert reciprocity (see J. Neukirch, *Algebraic Number Theory*, Springer, 1999), and the ring of integers and ramification of cyclotomic fields (L. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer, 1997). Our proposed application combines the common cut with the count of characters. It is distinct from the [fixed-sequence sieve](pairs.md). [Lean](EvenComparison.lean) covers a related comparison for explicit sine units only. It does not certify this density argument.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, writing and checks. No priority claim is made.
