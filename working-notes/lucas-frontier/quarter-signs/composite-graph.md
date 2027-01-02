# Deleting only the vertices that collide with the anchors

[Prime graph](sign-graph.md) · [Separate treatment for 3q](composite-pairs.md) · [Arithmetic check](audit-composite-graph.py) · [Output](audit-composite-graph.txt)

**Paper theorem on the terminal and sign tests.** Take any odd squarefree composite $N$ other than $3q$ with prime $q$. Put $G=(\mathbb Z/N)^\times/\{\pm1\}$, $d=|G|$, $D=\langle2\rangle$, $f=|D|\ge9$ and $r=d/f$. Write $B=\mathcal O_{\mathbb Q(\zeta_N)^+}/2$ and use $\operatorname{tr}$ for its $r$ component traces. Let $x_i$ be the reduced roots of the [five centers](zero-window.md#1-setup). At infinity put $\delta=0$. Elsewhere take $\delta$ to be the codimension in $B$ of the digits of $-1$ and all sine quotients, using the full conductor.

Fix labels $1,2$. For every prime $\ell\mid N$ delete all labels congruent to either anchor up to sign modulo $N/\ell$. Let $E$ count all deleted labels, including the anchors. Then
$$
 E\le 2\sum_{\ell\mid N}(\ell-1)
$$
by counting fibers of the restriction map on $G$. The anchors themselves are distinct modulo each complement up to sign, since $N/\ell>3$. Partition the remaining vertices by cosets of $D$. For an edge in one part require:

* its two endpoints are distinct up to sign modulo every $N/\ell$,
* the quartet with the anchors admits the starting aligned product, global division and the [sign test](zero-window.md#2-a-real-test-independent-of-h).

The first condition ensures unit root differences everywhere. Indeed neither the sum nor the difference of two labels can have the order of its root of unity a prime power. Finite-center denominators are units too, by the factorizations into $1\pm\zeta^i$ and $1\pm\zeta^{3i}$ factors. When $3\mid N$, the conductor $N/3$ still has at least two prime factors. Thus the same even-valuation argument as for [the split cubic](relative-norm.md#4-divisibility-on-usable-quartets) applies. The second condition still requires separate arithmetic inputs.

Let $b$ be the number of connected components of the accepted graph minus the number of **nonempty** parts. Then the first terminal vectors of its edges have rank at least
$$
                           r-\delta-E-b.
$$
In particular strict positivity forces joint success on an edge. The graph need not contain any doubling-paired edges. If a retained pair cannot be tested directly because its two vertices collide, a path can still recover its terminal vector.

## Proof

Before deleting vertices, use the map $v(j)=\operatorname{tr}((x_1+x_2)x_j)$. Differences within the parts span all paired vectors $v(j)+v(2j)$, including repeated labels. The paired vectors have rank at least $r-\delta$. Here are details of the composite modifications to the [prime proof](sign-graph.md#2-preserving-the-terminal-rank-with-missing-unit-digits).

Write $h=x_1^2+\sqrt{x_1}$. A binary mask $z$ annihilating the paired vectors makes $zh$ orthogonal to all $x_j$ under total trace. The original traces $\eta_i=\zeta^i+\zeta^{-i}$ form a normal basis at squarefree conductor by tensoring the prime integral bases and pairing opposite indices. Their reductions have degree $f$ at each place by preservation of the order of $\zeta$. At infinity $h$ is nonzero everywhere, so $z=0$.

In the remaining cases let $L$ be the digit span of codimension $\delta$. The differences of roots span a space containing $(1+\sigma_a)L$ with $a=2$ at even centers and $a=3$ at odd centers if $3\nmid N$. The same [sine identities](terminal-trace.md#the-span-bound) apply with unit subscripts. Thus $(1+\sigma_a)(zh)\in L^\perp$ by adjointness and translation invariance. This map on masks is injective. In fact at a place with $z=1$ its square is $u^4+u$ with $u=x_1+\epsilon x_a$, $\epsilon=(\sigma_a z)_v$. The prime proof uses only that $u$ is a nonconstant rational function of $\eta_1$ of degree at most four over the binary field. It cannot lie in $\mathbb F_4$ since $f>8$.

**When $3\mid N$ at the odd centers**, replace $a=3$ by the involution $a\equiv-1\bmod3$, $a\equiv1\bmod N/3$. With $s_i=1/(1+\zeta^i)$ the roots are $x_i=s_i+s_{3i}$. Consequently
$$
 x_i+x_{ai}+x_1+x_a=(1+\sigma_a)(s_i+s_1)
$$
because the lower-conductor terms cancel. This proves the required containment. For $\epsilon=0$ the preceding degree argument still applies. For $\epsilon=1$ write $\zeta=\tau\xi$ with $\tau$ of order three and $\xi$ of order $N/3$. Then $x_1+x_a=1/(1+\xi+\xi^{-1})$ by the [relative identity](composite-pairs.md#paired-terminal-vectors). Its degree is the doubling order up to sign modulo $N/3$, at least $f/2$ since the projection has kernel of size two. Thus it too lies outside $\mathbb F_4$. This proves injectivity and bounds the annihilator dimension by $\delta$.

Deleting one vertex costs at most one dimension from the span of all within-part differences, since any remaining vertex in that part can serve as reference. Finally adding $b$ auxiliary edges connects every nonempty part. The path sum now recovers all remaining differences, so the accepted-edge rank loses at most another $b$ dimensions. No admissibility of an auxiliary edge has been used.

## A direct test without the defect estimate

The [audit](audit-composite-graph.py) takes $N=16385=5\cdot29\cdot113$. Here $f=14$, $r=448$ and $E=284$. It constructs $\mathbb F_{2^{14}}$ by verifying a full power cycle. The recurrence $v_{i+1}=t v_i+v_{i-1}$ starting at $0,t$ produces the trace labels. The period and distinctness tests force $t=\eta_1$ for some primitive $N$th root, since a root of $X^2+tX+1$ has order dividing $N$ and a proper divisor would give fewer distinct values. Each doubling orbit gives one field component.

At every center, the actual dimension of the within-part difference span is **448 both before and after deletion**. Hence $b<448$ would suffice in this example. The check computes terminal ranks only. It supplies neither the real sign edges nor the starting alignment at this conductor. In particular there is no claim of a new Lucas index from this calculation.
