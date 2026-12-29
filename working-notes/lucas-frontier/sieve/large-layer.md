# A large exponent with a growing cofactor

**Proof draft for independent review.** Let $P,Q$ be coprime nonzero integers with nontorsion characteristic-root ratio. Use $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness first divides this sequence at the stated positive index, avoids $P^2-4Q$, and occurs there to odd order.

Write
$$
 n=2^b p^a t,\qquad b\ge0,\quad p\text{ an odd prime},\quad t\ge1\text{ odd},\quad p\nmid t .
$$

**Proposed theorem.** For each fixed sequence of either discriminant sign, all sufficiently large such $n$ have witnesses under condition (1) below. The threshold is independent of $b,p,a,t$. Two simpler ranges illustrate what this means.

* For $p=3$ it suffices that $t<3^{(a-3)/3}$. Every other odd prime may vary, and their number need not stay bounded.
* Fix $c\ge0$ and $\epsilon>0$. For all sufficiently large $p$ take any $t\le p^c$ and $a\ge(1/2+c+\epsilon)\varphi(p-1)$. There is no restriction on $b$.

This gives a way to vary the support even when neither the [fixed-support argument](fixed-primes.md) nor the [small-radical estimate](free-prime.md) applies. For instance one may take $a=6k+4$, $p=3$, $t$ any prime between $3^k$ and $2\cdot3^k$, and $b=0$, as $k$ tends to infinity. The argument does not settle balanced products or even every square of a prime for real roots.

![A large power of three permits a growing odd cofactor.](large-layer.svg)

**Idea.** Follow the last step from $p^{a-1}t$ to $p^a t$. A character detecting that step can also vary on $t$. Keep every residue modulo $t$ in the sign calculation. It replaces a single monomial by a row of $t$ consecutive monomials. The denominator advances by exactly $t$ steps. Consequently every row still has an isolated term in its own direction.

## 1. A precise bound

Let $v$ be the odd part of $\varphi(t)$, using order 1 at modulus 1. Put
$$
\begin{aligned}
 w_0&=v_p(2^{p-1}-1),&w&=w_0+v_p(\operatorname{ord}_v(2)),\\
 h&=(p-1)/2,&f&=\varphi(p-1),\\
 A&=2^{\omega(p-1)-1},& B&=1+(4A+1)\lceil\sqrt h\rceil,\\
 C_p&=2B+2h/\sqrt f .
\end{aligned}
$$
Here $\omega$ counts distinct prime divisors. Our sufficient condition is
$$
 p^{a-1-2w}>(t C_p)^f,\quad\text{or, at }p=3,\quad 3^{a-1-2w}\ge t . \tag{1}
$$
The spare exponent is for one sampling step. For the first example $w\le1+\log_3 t$. For the second, $\log_p C_p=1/2+o(1)$ and $w\le (p-1)\log_p2+c=o(f)$ by the standard lower bound $\varphi(r)\gg r/\log\log r$.

## 2. Signatures at one layer

Let $m=p^j t$, and let $\tau$ generate the order-$p$ kernel on removing one factor $p$ from $m$, acting trivially modulo $t$. Use $G=(\mathbb Z/m)^\times/\{\pm1\}$ and the binary vector space $V$ of functions on $G$. Our main lemma is that signatures of the real units
$$
 E_r(\zeta_m)=\zeta_m^{(1-r)/2}\frac{1-\zeta_m^r}{1-\zeta_m},
 \qquad S_r(x)=\lfloor rx/m\rfloor+\lfloor x/m\rfloor\pmod 2
$$
for positive odd units $r$ span a space containing $(1+\tau)V$ if
$$
 L=p^{j-2w}>(t C_p)^f,\quad\text{or, at }p=3,\quad L\ge t . \tag{2}
$$
In particular $j\ge2w$. Condition (1) gives this at both $j=a$ and $a-1$.

Suppose otherwise. The span is translation stable by the product rule for sine quotients. Apply the [cofactor transform](cofactor-derivation.md) with exponent $j$, through the geometric sum in its second section. Only $j\ge2w$ is needed up to this point. Write $d=p^w$, $M=dL$, $u$ for the lifted directions there and $u=d b_u+r_u$, $0<r_u<d$. The failed span supplies a character $\chi_p\psi$ nontrivial on $\tau$, with $\psi$ a character modulo $t$ extended by zero on nonunits. Taking $X=\chi_p(1+tM)$ of order $d$, we obtain
$$
 \sum_u\chi_p(u) W^{-b_u/u}
 \frac{\sum_{i=0}^{t-1}\psi(r_u+di)W^{i/u}}{1+W^{t/u}}=0
 \qquad(W^L=X^{1/t}). \tag{3}
$$
Inverses in exponents are taken modulo the order of the root. Each numerator has a nonzero coefficient since $d$ is invertible modulo $t$. At $p=3$ there is just one row, $u=1$. Its numerator has degree less than $t$ and cannot vanish at $L\ge t$ distinct roots.

For $p\ge5$ clear denominators in (3). The roots are distinct since $L$ is odd, so we have a relation modulo $W^L-X^{1/t}$. The directions in the [weighted chain lemma](weighted-chain.md) are $1/u\bmod M$, the shifts are $-b_u/u\bmod M$ and the coefficients are $\chi_p(u)\psi(r_u+di)$. The lemma excludes this relation by (2). Its explicit estimate uses just orthogonality and counting, independently of the optional approximation argument there.

## 3. Both signs of the discriminant

First assume $Q\not\equiv2\pmod4$. At $j=a$ the operator $1+\tau$ passes [the moving sign test](moving.md) with weight two. To verify the second condition there, sum over the 2-primary subgroup. The projected signatures lie in the translate ideal of its parity vector, up to constants. Indeed $S_r(x)$ is the parity difference of $x$ and $rx$ reduced modulo $m$. Multiplication by the 2-primary part of $r$ permutes the chosen representatives of the 2-primary subgroup up to signs. Each sign change contributes a constant since $m$ is odd. Apply $1+\tau$ once more to kill constants. It is invertible on its image because $p$ is odd. Thus the whole projected image of $1+\tau$ lies in the ideal, including the element $1+\tau$ itself by projecting a difference of coordinate vectors. This also puts every $1+\tau^k$ in the ideal.

For the first condition, 2 has order with $p$-part $p^{a-w_0}$ modulo $p^a$. At $t$ the valuation of its order is at most $v_p(\varphi(t))\le w<a-w_0$. The middle inequality follows from the order formula at $p^{v_p(v)}$, which divides $v$. Consequently a power of 2 generates the top order-$p$ subgroup acting trivially at $t$. This proves the first condition. The moving test now gives the assertion uniformly even as $b$ varies.

If $Q\equiv2\pmod4$ and $b\ge2$, sample at stride two as in [§4 of that proof](moving.md#4-a-sparse-operator-cannot-vanish-at-a-failure). For real roots one can also use [Granville, Theorem 3](https://arxiv.org/abs/1212.6306). For complex roots and $b=0,1$, sample at stride $p$. The new second coefficient is $Q^p$, divisible by four. Failure persists at $m'=p^{a-1}t$ or $2m'$ by [sampling](class-growth.md#6-repeated-primes-in-the-remaining-complex-family). We must account for the changing coefficients, so an eventual statement for each sampled sequence would be insufficient.

Use the [sign comparison](angle-lock.md#1-what-is-being-measured) directly at $m'$, testing its units $E_r$. With reference 1 the real discrepancy is a prefix or its complement. At failure the only possible odd finite contribution is over $p$, since $p^{a-1}>t+1$ by (1). Indeed at any other prime of the index the remaining order must divide that prime plus or minus one. At $p$ the top inertia subgroup fixes each prime and acts trivially on the residue field. Thus all finite contributions cancel on comparing a unit with its translate by the top generator, using $4\mid Q^p$ at two. By (2) at $j=a-1$, these translated differences span the whole nonfixed part, so the prefix is constant on each fiber above conductor $m'/p$.

Such a prefix is empty or full. Write $D=m'/p$. If it contains 1 it contains $1+(p-1)D/2$, hence also $(D-1)/2$, and the latter is in the fiber of the last unit $(m'-1)/2$. Thus the normalized sampled angle has distance at most $1/m'$ from an endpoint of $(0,1/2)$. The [elementary endpoint bound](linear.md) gives $m'\le2\pi Q^{p/2}$. For bounded $p$ this bounds $n$ since $b\le1$. For growing $p$ it contradicts (1), since $(a-1)\log p\gg\varphi(p-1)\log p$ grows faster than $p$. This proves the uniform assertion.

## Checks and limits

Use Python 3 and SymPy. The [transform check](audit_cofactor.py) tests inner sums, separate residue columns and formal independence, with [recorded output](cofactor.txt). The [rank check](audit_large_layer.py) tests the conclusion of the signature lemma directly on 140 mixed odd layers below 1600. Exactly 101 pass. The other 39 show why a rank hypothesis cannot simply be assumed at every layer. For instance $p=3,j=2,t=17$ fails. None of these failures implies failure of the Lucas assertion.

The proof relies on the indicated earlier drafts, including the short-product argument for the moving test. These are paper arguments pending independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
