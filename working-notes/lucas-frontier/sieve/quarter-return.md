# A returning prime cannot be 1 modulo 4

**Proposed result for review.** Use the [mixed squarefree hypotheses](sqfree.md). Thus $P,Q$ are coprime nonzero integers, $Q\equiv2\pmod4$, $P^2<4Q$, and $n=2^b hq$ is squarefree with $q$ the largest prime, $h$ odd and **composite**. In particular $n$ has at least three odd prime factors. If $q\equiv1\pmod4$, there is a prime away from the discriminant first appearing with odd valuation at $n$.

The [doubled-exponent comparison](shifted-jacobi.md) already excludes $q\equiv5\pmod8$. For $q\equiv1\pmod8$ it puts two folded angles in opposite halves. Here the [paired sign equations](compression.md) put them in the same half, and more precisely in the same quarter. The argument works with arbitrarily many factors of $h$.

![The paired sign tests force the folded angle into the opposite half from the Jacobi signs.](quarter-return.svg)

The [shorter proof for both branches](squarefree-complete.md) avoids this digit comparison. We keep it as a second argument for this branch and for the stronger restrictions it gives on the angle.

## Two matching digits

Suppose a witness is missing. Write $N=hq$, $\lambda=\xi/\pi$ in the notation of [the comparison](shifted-jacobi.md), $K=\lfloor N\lambda\rfloor$ and $a=\lfloor h\lambda\rfloor$. Define
$$
 C(t)=\#\{1\le j\le t:(j,h)=1\}\pmod2.
$$
The angle ratio $\lambda\in(0,1/2)$ is irrational by nontorsion. We first show that in either surviving branch
$$
 C(K)=1. \tag{1}
$$
Indeed the sign of $A_n$ is $(-1)^{C(K)+C(a)}$ by [counting negative real factors](realization.md), deleting the multiples of $q$. At the lower index $H=2^bh$, the same count gives $L=\operatorname{sgn}A_H=(-1)^{C(a)}$. The latter uses $\varphi(h)/2$ even when $b=1$. Write $e=-(-1/q)$, so $\operatorname{sgn}A_n=e$. By the doubled-exponent comparison, with $h=3m$, $\{m\lambda\}<1/6$ or $\{m\lambda\}>5/6$. Consequently its $C_m=\operatorname{sgn}\cos(2m\xi)$ is positive and $L=-e$. This proves (1).

For $B=2,4$ use the odd unit multiplier $r=N+B$ in [the paired equation (1)](compression.md#1-the-sign-equations). It reads
$$
 \sum_{\substack{j\le K\\(j,h)=1}}\left\lfloor\frac{rj}N\right\rfloor+
 \sum_{\substack{j\le y\\(j,h)=1}}\left\lfloor\frac{rj}h\right\rfloor
 =
 \sum_{d\mid h}[2(r^{-1}\bmod qd)>qd]\pmod2,\qquad y=K\bmod h.
 \tag{2}
$$
The right side vanishes. For $B=2$ every bit is one. For $B=4$ the bit is $[qd\equiv1\pmod4]$. As $d$ runs through divisors of $h$, each attained residue modulo 4 occurs evenly, since $h$ has at least two prime factors.

In the floors, the terms from $N$ are $j$ and $qj$. Write $c=\lfloor K/h\rfloor=\lfloor q\lambda\rfloor$. A whole block of length $h$ contains an even number of odd units, namely $\varphi(h)/2$ by pairing $j,h-j$. Translating a whole block by $h$ preserves this count. But the last partial block is translated by $ch$, so after combining the sums we must keep the extra bit $c C(y)=c$. For any integer $i$ we have
$$
 C(ih/B)=C(iqh/B)=0 \qquad (i\ge0).
$$
Indeed inclusion-exclusion gives $C(zh/B)=\sum_{d\mid h}\lfloor zd/B\rfloor\bmod2$. For $B=4$ and $z$ odd the bit on odd arguments $w$ is $[w\bmod8\in\{5,7\}]$, additive under multiplication. For $B=2$ use $[w\equiv3\pmod4]$ instead. Even $z$ reduces to a smaller denominator or a constant bit. Each constant and each prime contribution repeats evenly.

Count each remaining floor by its positive integer heights. Before each height the relevant prefix has parity zero by the last display. Each attained height therefore contributes $C(K)=C(y)=1$. There are $\lfloor B\lambda\rfloor$ and $\lfloor B\{q\lambda\}\rfloor$ such heights. For the first count the boundaries $iN/B$ need not be integers. If a boundary lies between $K$ and $N\lambda$, its zero prefix would give $C(K)=0$, impossible. The same argument applies between $y$ and $h\{q\lambda\}$. Consequently
$$
 \lfloor B\lambda\rfloor\equiv\lfloor B\{q\lambda\}\rfloor+c
 \equiv\lfloor B\rho\rfloor\pmod2
 \qquad (B=2,4). \tag{3}
$$
Here $\rho=\operatorname{dist}(q\lambda,2\mathbb Z)$ equals $\{q\lambda\}$ for even $c$ and $1-\{q\lambda\}$ for odd $c$. Reflection complements the floor parity because $B$ is even and the angle is irrational. Thus $\lambda$ and $\rho$ lie in the same quarter.

## The contradiction

Suppose $q\equiv1\pmod8$. Put $j=(q-1)/2$ and $x=\{j\lambda\}$. The [adjacent-angle inequalities](sqfree.md#4-two-adjacent-exponents) give $0<x<1/2$ and $x+\lambda>1/2$. Hence
$$
 1/2<2x+\lambda<3/2.
$$
But $q\lambda=2j\lambda+\lambda$ differs from $2x+\lambda$ by an even integer. Therefore $\rho>1/2$, already contradicting (3) at $B=2$.

## Additional matching digits

Let $v_2$ denote the exponent of 2 and put
$$
 W=\sum_{p\mid h} w_p,\qquad w_p=2^{v_2(p^2-1)-3},
$$
where $p$ runs over primes. The proof of (3) works for **every** $B=2^t$ with $t\ge2$ and $2^{t-2}<W$. Thus $\lambda$ and $\rho$ lie in the same interval of length $2^{-t}$ in the dyadic partition. Each prime contributes at least one, so three distinct primes of $h$ force the same eighth. A single prime can contribute much more. For example $257\mid h$ contributes 64, so with any further prime the angles agree through eight binary digits.

Here is why these weights occur. On odd residues modulo $2^{t+1}$ define
$$
 f(u)=\lfloor u/2^t\rfloor\bmod2,\qquad
 T_p f(u)=f(pu),\qquad D_p=1+T_p
$$
over $\mathbb F_2$. The prefix sum over divisors is $\prod_{p\mid h}D_p f$ evaluated at the given odd argument. Even arguments reduce to smaller powers as before. Let $J=2^{t-2}$. The identities
$$
 D_{-1}f=1,\qquad D_5^J f=D_{5^J}f=1
$$
follow from complementation and $5^J\equiv1+2^t\pmod{2^{t+1}}$.

Each odd residue is uniquely $\pm5^a$, $0\le a<2^{t-1}$. Indeed $v_2(5^a-1)=2+v_2(a)$ for $a>0$ by repeated squaring and the odd geometric sum, so 5 generates the residues equal to 1 modulo 4. If $p\equiv\pm5^a$ with $a>0$, then $v_2(p^2-1)=3+v_2(a)$. To see this, the factor $p\mp1$ has valuation $2+v_2(a)\le t$ and the other factor has valuation one.

Replace each $D_p$ by $D_{5^a}$. The discrepancy for a minus sign is $T_{5^a}D_{-1}$, which has no effect in the product since $D_{-1}f$ is constant and there is at least one more difference. A zero $a$ now makes the product zero. Otherwise $D_{5^a}$ is $D_5^{w_p}$ times a polynomial in $T_5$ taking value 1 at $T_5=1$. This follows by factoring $1+X^a=(1+X^{w_p})(1+X^{w_p}+\cdots+X^{a-w_p})$ and using $1+X^{w_p}=(1+X)^{w_p}$. The product thus kills $f$ when $W>J$.

For the right side of (2), the inverse modulo $qd$ equals $(1+qd z)/B$ with $z=-(qd)^{-1}\bmod B$ in $[1,B-1]$. Its upper-half bit is $[2z>B]$ for $B\ge4$ since $z$ is odd. As a function of the odd input $qd$ this bit changes by one on negation and is invariant under multiplication by $5^J$. The same argument annihilates it for $W\ge J$. This proves all the asserted matches.

**Boundary of the argument.** At $W=J$ each $a$ is nonzero, since $p\equiv\pm1\bmod 2^{t+1}$ would give $w_p\ge J$ by itself. Thus $\prod_{p\mid h} D_p f=1$ because $D_5^J f=1$ and the remaining polynomial preserves constants. Every odd numbered boundary now has prefix parity one, so the previous proof cannot infer the next digit. In fact if $W<J$ the prefix function is nonconstant on odd arguments. Applying $D_5^{J-W}$ would otherwise give zero instead of one. The strict inequality is exact for vanishing of all odd boundary parities.

A concrete check shows why the extra digit needs another idea. Take $h=105$, $q=211$, $\lambda=4/71$ and hence $\rho=8/71$. Then $W=4$. The first three digits agree and the fourth differs. Nevertheless the paired equations at $B=2,4,8,16$ all hold, as do the indicated sign tests in the audit. This is only a model of selected inequalities. It cannot be a Lucas counterexample, since $\lambda$ is rational and [the full paired test at 105](bridge.md) already excludes failure. The tested conditions are strict at this angle, so nearby irrational angles give the same obstruction to inferring a fourth digit from these tests.

In particular the remaining case requires $q\equiv3\pmod8$ and a short displacement between the two angles. The argument does not eliminate that branch. The former angle model $h=31209$, $q=62417$, $\lambda=22/61$ passes selected earlier signs but fails the quarter comparison.

**Checks.** [Direct integer audit](audit_quarter_return.py) compares the two sides with the digit formula on 7,747,547 samples and tests the boundary and inverse parities in 219 cases. An additional 3,664 cases test the three boundary classifications. The audit detected the extra partial-block bit in the original derivation. For example $h=15$, $q=31$, $K=16$, $B=2$ gives left side one in (2), while omitting the correction gives zero. This example tests the floor conversion without presupposing (2).

~~~sh
python3 -B audit_quarter_return.py
~~~

This is a paper argument conditional on the cited arithmetic inputs. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and writing. Independent external review is pending.
