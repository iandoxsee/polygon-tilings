# When the sign group has even order

This addendum to [the faithful character argument](faithful.md) handles certain largest primes congruent to one modulo four. It uses the same [projection](projection.md) and [reciprocity hypothesis](../reciprocity/signs.md).

Let $q\equiv1\pmod4$ be prime, $G=\mathbb F_q^\times/\{\pm1\}$, $|G|=kD$, with $k$ a power of two and $D>1$ odd. Write $G=K\times L$ with $|K|=k$ and $|L|=D$. Suppose

* both $2$ and $3$ have nonidentity components in $L$,
* a power of $2$ equals $-1$ modulo $D$,
* $q>(k\cdot2^{\omega(D)})!$.

Then the largest-prime test succeeds with any number of smaller primes above three, subject to the following explicit budget. For each distinct smaller prime $p>3$ used whose class is in $K$, charge $1/\operatorname{ord}_G(p)$. Other primes are free. The sum of charges must be **strictly less than one**. As before, exponents are unrestricted except that there is at most one factor of three.

In particular there is **no restriction on the smaller primes** when $q\equiv5\pmod8$. Indeed $k=2$ and at most one smaller prime can have order two. As an example $q=1000589$ has $D=250147$ prime and the order of $2$ modulo $D$ is $250146$. Neither $2$ nor $3$ has square equal to $\pm1$ modulo $q$.

## Proof

Keep the previous notation $f(x)=[x>q/2]$ on nonzero residues represented below $q$. Here adding the Legendre bit no longer makes $f$ a function on sign classes. Instead choose arbitrary representatives $E$ in $\mathbb F_q^\times$ of the elements of $K$ and put
$$
 F(x)=\sum_{e\in E}f(ex).
$$
This is a function on $G$, since $k$ is even. If $v\in K$ then $F(vx)+F(x)$ is constant in $x$, from the signs used when the representatives are permuted. In particular all differences of $F$ descend to $L$. Let $A=\prod_{p\mid D}\Delta_{t_p}$ with $t_p$ of order $p$, over primes.

We have $AF\ne0$. Indeed a vanishing relation would give a sum of $k\cdot2^{\omega(D)}$ translates of $f$ with distinct sign classes, identically zero. The length bound in the companion note applies verbatim starting with $b(x)=f(x/2)$ instead of $g$. After additive Fourier transformation the only required property of the multipliers is that they are distinct up to sign, which gives distinct absolute values in the lattice argument. Since $AF$ is constant on $K$-cosets, this implies that $F|_L$ has a faithful character in its support. So does the inverse character by squaring.

Write $I=\Delta_3\Delta_{1/2} f$. As before this is the indicator of the interval $q/6<j<q/2$ on sign classes and, for any multiplier $w$,
$$
 \Delta_w J_q(u)=\sum_{x\in G} I(x)\,(\Delta_w f)(xu/2).
$$
In this formula choose odd representatives for arguments of $J_q$. The difference $\Delta_w f$ is well defined on sign classes. For $w$ generating $L$, sum over shifts $u\mapsto vu$ with $v\in K$ and group $x$ by its $L$ component. This gives
$$
 \Delta_w\left(\sum_{v\in K}T_v J_q\right)(u)=
 \sum_{x\in L}(\Delta_3\Delta_{1/2} F)(x)\,(\Delta_w F)(xu/2).
$$
The right side is a correlation on $L$. The two factors retain the faithful inverse pair just found. Indeed the components of $3,1/2,w$ in $L$ are nonidentity and shifting $F$ by elements of $K$ only adds constants. Thus
$$
 A\sum_{v\in K}T_v J_q\ne0.
$$

Finally $A$ kills constants and the Legendre bit. As in the [largest-prime proof](largest.md), all smaller prime factors with order divisible by some odd prime act injectively by differences on its image. For the remaining factors choose a generator $v$ of $K$ and put $R=1+T_v$. Then $R^k=0$ and $R^{k-1}=\sum_{u\in K}T_u$. A factor of order $r$ in $K$ gives $\Delta_p=R^{k/r}$ times an invertible polynomial in $R$, by writing $p=v^{(k/r)b}$ with $b$ odd. The budget says the product uses at most $k-1$ powers of $R$. If the product killed $AJ_q$, then $R^{k-1}AJ_q$ would vanish as well. This contradicts the formula above.

This is a working argument for independent review. The project used Astra 6.3 extensively, with ChatGPT and Codex assistance on the mathematics, code and writing.
