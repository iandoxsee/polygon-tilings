# Earlier witnesses cannot all be small

**Proof draft for review.** Fix a coprime nondegenerate Lucas sequence in the [notation of the integer test](escape-filter.md). Write $J_d$ for the product of primes outside the discriminant appearing for the first time at $d$ and having odd exponent there. Use $J_1=1$. We claim that for some effective $c>0$ depending on the sequence,
$$
          \prod_{d\mid n}J_d\ \ge\ n^c
$$
for **every sufficiently large integer $n$**, with either sign of the discriminant. Thus even if the witness at $n$ is missing, the witnesses at proper divisors must together contribute at least this much. This does not give a witness at $n$ itself.

The difficulty is that a prime of odd exponent in $U_n$ can have even exponent at its first appearance. We select a large divisor of $n$ where this change of parity causes no loss. The selection uses a forest on the index primes.

## 1. The stronger filtered statement

Take any squarefree $D\mid n$, and let $H$ be the part of $n$ on the primes of $D$, **including their full powers**. For $D=1$ put $H=1$. Retain the divisors $d$ with $H\mid d\mid n$. Let $B$ be the product of those primes $\ell$ for which

* $\ell\parallel n$ and $\ell\nmid 2DQ\Delta$,
* $\ell$ first divides at $H$ with positive even valuation.

Then
$$
 \boxed{\displaystyle
 \log(n/B)\ \ll_{P,Q}\ \varphi(D)\log(2D)+
                          \sum_{H\mid d\mid n}\log J_d .}                     \tag{1}
$$
The constant is independent of $D$ and $n$. Here $H$ is the index forced by retaining all the prime powers from $D$. The opening assertion follows at $D=1$ because $B=1$. For fixed $H$ the factor $B$ divides $|U_H|$ and is bounded. It is also one whenever every prime outside $D$ in $n$ occurs at least twice.

**Example.** In Fibonacci take $n=3\cdot7\cdot13$, $D=1$. The ranks of $3,7,13$ are $4,8,7$. The only possible edge among these vertices goes from 13 to 7. Keeping 3 and 13 gives the divisor 39. The prime 13 cannot now change parity via rank 7 since 7 no longer divides the retained index.

![Separating the index primes 7 and 13](escape-forest.svg)

## 2. Choosing a large divisor

Use as vertices all prime divisors of $n$ outside $D$ and $B$, including primes of $2Q\Delta$ if present. For each vertex $\ell\nmid2Q\Delta$ let $r_\ell$ be the reduced order of $\gamma=\alpha/\beta$, equivalently the first rank of $\ell$. If any vertex divides $r_\ell$, draw one edge from $\ell$ to such a vertex. Since $r_\ell\mid\ell\pm1$, every such vertex is smaller than $\ell$ (for odd $\ell$ the integer $\ell+1$ is even and composite). This gives a forest. Indeed the largest vertex of any undirected cycle would have two outgoing edges.

Color each tree in two colors and keep the heavier color overall, giving $\ell$ weight $v_\ell(n)\log\ell$. Include $H$ and all retained prime powers, except that if $\ell\nmid2Q\Delta$, $r_\ell=H$ and $\ell$ first occurs with even valuation we round its exponent **down to even**. Such vertices cannot be singletons by the definition of $B$. At least two thirds of the weight of each retained vertex survives. The divisor $n'$ obtained satisfies
$$
 H\mid n'\mid n,\qquad \log n'\ge\tfrac13\log(n/B).
$$

For each good prime $\ell\mid n'$ outside $D$ with $H\mid r_\ell\mid n'$, necessarily $r_\ell=H$. Otherwise some retained vertex divides $r_\ell/H$. An edge was drawn from $\ell$, and its target divides $r_\ell$ and must therefore have been retained too. This contradicts the coloring.

## 3. Why the height bound sees only witnesses

Let $t'=n'/D$, $K=\mathbb Q(\gamma)$ and $L=K(\zeta_D)$. Consider the nonzero element $z=\gamma^{t'}-\zeta_D$. Outside primes over $2DQ\Delta$, suppose a place above $\ell$ gives $z$ odd valuation. Reduction gives $r_\ell/\gcd(r_\ell,t')=D$, equivalently $H\mid r_\ell\mid n'$. Since the $D$th roots remain distinct, the valuation is that of $\gamma^{n'}-1$. There is no ramification above $\ell$ here.

* If $\ell\nmid n'$, the valuation is exactly $v_\ell(U_{r_\ell})$ by the geometric sum. Thus $\ell$ contributes to $J_{r_\ell}$.
* Otherwise $r_\ell=H$ by the selection. Binomial expansion at the unramified odd prime gives
$$
                v_\ell(U_{n'})=v_\ell(U_H)+v_\ell(n').
$$
If the first valuation were even, the second would have been rounded to even. Thus $\ell$ contributes to $J_H$.

Each rational prime contributes with total residue degree at most two. Over any place of $K$ there is at most one place where $z$ vanishes, of relative residue degree one. A Galois automorphism over $K$ carrying one such place to another must fix $\zeta_D$ by distinct reduction. This also gives trivial decomposition group at a contributing place.

The field $L(\sqrt z)$ has degree at most $4\varphi(D)$, and its log absolute discriminant is
$$
 O_{P,Q}\left(\varphi(D)\log(2D)+\sum_{H\mid d\mid n}\log J_d\right)
$$
by the quadratic discriminant bound and [cyclotomic compositum estimate](free-prime.md#field-discriminant). Only primes above $Q$ need be added to the infinite places for integrality. The point $X=\gamma^{\lfloor t'/4\rfloor}$, $Y=\sqrt z$ satisfies $Y^2=\gamma^{t'\bmod4}X^4-\zeta_D$. The polynomial is separable, and its height is bounded independently of $D$. [Bérczes–Evertse–Győry, Theorem 2.2](https://arxiv.org/abs/1301.7168) as applied in [the quartic argument](free-prime.md#applying-the-height-theorem) bounds $\log(2+h(X))$ by the same expression. This bounds $\log n'$ as well since $h(\gamma)>0$ and $\log D$ is absorbed. Section 2 now proves (1).

## 4. What the real-root result would add

For real roots the [return theorem draft](return-rank.md) removes $B$ from (1). Indeed each prime of $B$ outside the fixed divisors of $P$ has $H>2$. For $H\ell\ge13$ the return theorem gives a witness at $H\ell\mid n$. That witness is at least $H\ell-1$ by its order, hence larger than $\ell$. Different primes of $B$ give different ranks. Thus $\log B$ is paid for by the sum already on the right, up to a bounded error. The same reasoning works for any subset of such returns that is independently certified.

For complex roots this isolates a specific possible loss. A large product of primes of **even** initial valuation at the single rank $H$ would have to return without witnesses at $H\ell$ to escape both arguments. Even removing that loss would leave a separate issue. The sum in (1) includes lower ranks, which can in principle supply its entire value.

The [finite audit](audit_escape_filter.py) tests the selection and parity mechanism. The argument uses an external height theorem and is not formalized in Lean. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, checks and exposition.
