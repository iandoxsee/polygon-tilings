# A joint bound for real Lehmer sequences and multiple Lucas witnesses

[Previous Lehmer argument](../sieve/lehmer-even.md) · [Earlier squarefree result](../sieve/many-witnesses.md) · [Joint bound](joint-bound.md) · [Jacobi checks](audit_lehmer_joint.py)

**Proof draft.** Take coprime integers $A,t$ with $A>0$, $B=A-4t>0$ and $v_2(t)=2$ or $3$. Put
$$
 \theta=(\sqrt A+\sqrt B)/2,\quad \psi=(\sqrt A-\sqrt B)/2,\quad
 W_n=\begin{cases}
 (\theta^n-\psi^n)/(\theta-\psi)&n\text{ odd},\\
 (\theta^n-\psi^n)/(\theta^2-\psi^2)&n\text{ even}.
 \end{cases}
$$
Set $L=\max(A,B)$ and let $D_0$ be the odd squarefree part of $|t|L$. Use the product of primes of odd valuation. Set $c^2=t/(4L)$ to select the type in [the cutoff table](joint-audit.md).

**Proposed theorem.** At every $b>30$ without a prime outside $AB$ first dividing $W_b$ to odd order, all restrictions of the joint bound hold with tested order $b$ itself. Thus every index past $O_\epsilon(D_0^{1+\epsilon})$ has a witness, with the explicit constants there. The table applies unchanged. So do the [prime and dyadic](linear.md) and [squarefree](squarefree-linear.md) linear bounds. In particular for prime $D_0>30$ it suffices that
$$
             b>\begin{cases}
                 D_0+1 & v_2(t)=2,\\
                 2(D_0+1)&v_2(t)=3.
             \end{cases}
$$
No rationality of either square root is assumed. Negating $\psi$ exchanges $A,B$ and changes the sign of $t$.

## 1. Why this matters to Lucas sequences

For $v>0$, $v_2(v)=2,3$, take any odd $P>2v$ coprime to $v$. Use $A=P+2v,t=v$. Then
$$
                  U_n(P,v^2)=W_{2n},\qquad AB=P^2-4v^2.
$$
For every sufficiently large **odd** $n$, the witnesses at $n$ and $2n$ have distinct orders $n,2n$ for $\theta/\psi$ and both become first divisors at $n$ after squaring. At the first prime $\theta^n+\psi^n$ is a unit, so the exact odd valuation is preserved. Thus every such odd $n$ has **at least two distinct witnesses**. For even $n$ use the single witness at $2n$. Negating $P$ changes only signs. This extends the real squarefree-composite application to arbitrary sufficiently large odd indices. The older theorem also has nonreal cases outside this argument.

For example $P=35,v=4$ gives $D_0=43$, and hence two witnesses at every odd $n>44$ by the prime result. More generally take $P=p-8,v=4$ for any prime $p>30$ to get two at every odd $n>p+1$.

For any even stride $s$ the Lucas pair $P_s=\theta^s+\psi^s$, $Q_s=t^s$ is integral and coprime by the trace recurrence for the squared roots. Its discriminant is $AB W_s^2$ and $U_n(P_s,Q_s)=W_{sn}/W_s$. For $n$ past the Lehmer cutoff and $n>s+1$ it has at least
$$
                 \#\{d\mid s:\gcd(n,s/d)=1\}
$$
distinct witnesses. Indeed an order $nd$ becomes $n$ on taking the $s$th power precisely under the displayed condition. These primes miss $W_s$. Raising a ratio already 1 modulo the prime to $s/d$ preserves valuation since $nd\mid\ell\pm1$ forces $\ell>s$ for a witness $\ell$. Thus for fixed $s$ all sufficiently large $n$ coprime to $s$ have at least the number of divisors of $s$ witnesses.

## 2. The order calculation

The initial terms $W_1,W_2,W_3,W_4$ are $1,1,A-t,A-2t$. The recurrence $W_{j+4}=(A-2t)W_{j+2}-t^2W_j$ gives odd integers coprime to $t$, positive since $\theta>|\psi|$. For $j>2$ write $C_j=\Phi_j(\theta,\psi)$. The factorization $W_n=\prod_{j\mid n,\ j>2}C_j$ gives positive odd integers by induction and integrality of $\theta,\psi$.

At $\ell\mid C_b$ the roots are units and $g=\psi/\theta$ has order $b/\ell^{v_\ell(b)}$ on reduction. This follows by stripping the characteristic power in the cyclotomic polynomial. The order divides $\ell\pm1$ by $g+g^{-1}=A/t-2$. Off-index primes therefore have order $b>2$, avoid $AB$ and occur first in $W_b$ with the exact valuation in $C_b$. Among index primes only the largest odd prime $q$ can occur, since every other prime must divide $q\pm1$.

When $4\mid b$ we can finish at once. The squared roots have Lucas pair $(A-2t,t^2)$ and $\Phi_b(\theta,\psi)=\Phi_{b/2}(\theta^2,\psi^2)$. A Lucas witness at $b/2$ has exact order $b$ before squaring because $b/2$ is even. The third row of the joint bound uses $b$ and $|t|L$ as required. Here the first two table types might interchange when $t<0$. For the linear bounds this is irrelevant, and for the list at $4\mid b$ both types have precisely the same rows, including the alternate test.

## 3. A Jacobi identity for odd samples

We first work at odd $b$. Adapt [Lehmer even §2](../sieve/lehmer-even.md), this time with $4\mid t$. For odd positive $r,d$ put $R=(r-1)/2$, $J=(d-1)/2$, $\kappa=[A\equiv3\bmod4]$ and $F_r=t^{-R}W_r$. For $(r,d)=1$,
$$
                   \left(\frac{F_r}{W_d}\right)
                          =\left(\frac rd\right)^\kappa.              \tag{1}
$$
Jacobi symbols of rationals use inverses of the denominators. Modulo $W_d$ one has $g^d=1$ and the length $d$ geometric sum zero. Hence $F_r=g^{-R}(1+\cdots+g^{r-1})$ is periodic modulo $2d$ in the index and odd under negation. These congruences descend from the integral root ring with $t$ inverted. By the odd Lucas polynomial $W_d\equiv A^J\bmod4$ and $W_d\equiv(-t)^J\bmod A$. Moreover $F_{d+2}^2\equiv A/t\bmod W_d$. Thus
$$
   (t/W_d)=(A/W_d)=\big((-1)^\kappa(-t/A)\big)^J .
$$
Here $(-t/A)$ denotes a Jacobi symbol. Consequently exchanging $r,d$ in the left side of (1) gives sign exponent $\kappa RJ$, because the two normalization terms cancel. This is the reciprocity sign on the right. Negating $r$ contributes $(-1)^{\kappa J}$ on either side. Reducing the larger index to the absolute least residue modulo twice the smaller and exchanging now proves (1) by descent to 1. The symbols are nonzero as the same descent preserves their absolute values.

## 4. Excluding a returning prime in an individual factor

Suppose $b=q^a h$ is odd with $a\ge1$, $(q,h)=1$, $h>1$, and $q\mid C_b$. Write $m=b/q$. Then $g$ has order $h$ modulo $q$, so $q\nmid AB$ and $q\ge5$. The root field is unramified there. Raising $g^m$ to $q$ increases the valuation of its difference from 1 by exactly one by binomial expansion. In $W_b/W_m$ only $C_b$ can contribute at $q$, by the order rule. Thus $v_q(C_b)=1$.

Use $F_r(g^s)$ to denote the normalized geometric sum at the sampled ratio. For odd $s$ the new parameters are $A_s=(\theta^s+\psi^s)^2$ and $t^s$. Indeed $A_s=A V_s^2$ with $V_s$ the odd integer $W_s$ for the sign-swapped parameters $(B,-t)$. It is coprime to $t$ by the recurrence. Thus $\kappa$ stays fixed. For an odd positive $r$ nonsquare modulo $q$ we have
$$
 C_b=\prod_{u\mid\operatorname{rad}(h)} W_q(\theta^{m/u},\psi^{m/u})^{\mu(u)},
 \qquad F_r(g^m)=\frac{F_{ru}(g^{m/u})}{F_u(g^{m/u})}.
$$
The first identity follows by cancelling cyclotomic divisors. In the second, take symbols against the corresponding sampled $W_q$. Both indices $ru,u$ are prime to $q$, so (1) gives $(r/q)^\kappa$ each time. The product over $u$ is one. But $F_r(g^m)\equiv r\bmod q$. Failure would give $C_b=qY^2$, contradicting that product. All symbols are defined by (1), also before cancelling any denominator factors.

For $b=2j$ with $j$ odd, $C_{2j}(\theta,\psi)=C_j(\theta,-\psi)$. The same odd argument excludes the old prime when $j$ has two or more distinct prime factors.

## 5. Interface to the trace calculation

For $b=N,2N$ with $N$ odd choose $Z^2$ primitive of order $b$. Pairing inverses gives the block
$$
 A-t(Z+Z^{-1})^2=B-t(Z-Z^{-1})^2.
$$
Use the left side if $t>0$, the right side otherwise. Divide by $L$ and split as in [Joint bound §1](joint-bound.md) with $c^2=t/(4L)$. All factors $1\pm2c(Z+\operatorname{sign}(t)Z^{-1})$ are totally positive because $L>4|t|$. Off the index, the block at a divisor of $C_b$ has even valuation at failure by the unique degree-one place argument of [Split four §2](../sieve/split-four.md), since the block prescribes the residue of $Z^2+Z^{-2}$. Such a prime misses $AB$. Within the block the normalized factors have sum 2.

The only possible remaining old prime is $q$ at $b=q^a,2q^a$. The real field generated by $Z^2+Z^{-2}$ has ramification index $\varphi(q^a)/2$ there. The larger real field containing the dyadic and odd levels of the joint argument has ramification index $\varphi(q^a)$ since inertia fixes the dyadic roots and injects modulo conjugation. Thus the valuation of the block becomes even at every place. When $c$ is integral at $q$, any zero belongs to only one factor and has even valuation.

At any odd pole of $c$ the term $Z+\operatorname{sign}(t)Z^{-1}$ is a unit unless $Z^2$ reduces to $-\operatorname{sign}(t)$. In that exceptional case the order is $q^a$ or $2q^a$ and the term has normalized valuation $1/\varphi(q^a)<1/2$. In either case the normalized factors have the same negative valuation at every place over the given prime. This also supplies the uniform parity needed for the absolute-symbol argument. At two all factors are units. These are exactly the inputs for the joint and squarefree proofs, with $b$ unchanged even when $b=2N$.

[The independent check](audit_lehmer_joint.py) evaluates the odd recurrence rather than the sampled proof formulas for the underlying terms. The [output](lehmer-joint-checks.txt) includes mixed returns and separately tracks old prime powers. The global proof is not formalized.
