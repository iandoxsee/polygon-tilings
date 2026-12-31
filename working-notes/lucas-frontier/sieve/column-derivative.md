# A second sign test removes the two separate column conditions

**Proof draft for independent review.** Ian Doxsee used Astra 6.3 extensively. The inputs are the Hilbert-symbol calculations in [the outside comparison](outside-pair.md). The [Lean calculation](ColumnDerivative.lean) proves the implication from the correlations to (2). The field and reciprocity arguments remain written proofs.

The old test asked for **each** of two weighted columns to vanish. A single unit in the original field can make their **sum** sufficient. We can then remove every large coefficient-field calculation by taking norms. We illustrate this at two nonsquarefree conductors, outside the scope of [the squarefree composite argument](four-complex.md).

![Equal columns at index 1421](column-derivative.svg)

## Statement

Let $Q=4c$ with $c$ odd, $P$ an integer coprime to $Q$ and $\Delta=P^2-4Q$. Use the recurrence and witness conventions of [the outside comparison](outside-pair.md). Take $W=P^2$ if $c>0$ and $W=\Delta$ if $c<0$. For $c>0$ with nonreal roots one may also choose $W=\Delta$, if convenient. Put $D$ equal to the squarefree part of $|cW|$.

Choose a row below. With $Z^3+Z+1=0$ and $Z\in\mathbb F_8$, write
$$
 d=49b,\qquad
 \chi(x)=Z^{3(\log_3(x\bmod49)+\log_g(x\bmod b))}.
$$
The logarithms are discrete indices in the two indicated small cyclic groups, used only to specify a character modulo $d$.

| $d$ | $b$ | $g$ | $\chi(2)$ as power of $Z$ |
|---|---|---|---|
| 1421 | 29 | 2 | 4 |
| 2107 | 43 | 3 | 5 |

Take $N=dm$ with $m$ odd, squarefree and coprime to $d$. Require
$$
 \chi(p)\ne 1\quad\text{for each prime } p\mid R=D/\gcd(D,N).
$$

**Claim.** At each of $n=N$ and $n=2N$ a failure requires the largest prime $q$ of $N$ to divide $m$ and to occur to odd order in $C_n$. Thus it must first appear at $n/q$, which must divide $q-1$ or $q+1$. In particular the witness is guaranteed under the displayed character hypothesis when $m=1$ or $q\mid d$ or $n/q>q+1$. There is no upper bound on the primes of $R$ or on their number. For real roots even this return can be excluded by [the return theorem](return-rank.md).

For instance at $Q=20$, the prime 5 has nontrivial character in both rows. Thus every coprime $P$ works at $1421,2842,2107,4214$, and the cofactor rule applies. This example remains valid on multiplying $Q$ by any odd square, subject to coprimality.

![Equal columns at index 1421](column-derivative.svg)

## 1. The descent for the product signs

Write $s=1$ for $n=N$ and $s=-1$ otherwise. Use compatible $z=\zeta_N,t=\zeta_f$ with $f=dR$, and put
$$
 B=P^2-2Q-sQ(z^2+z^{-2}),\qquad A=1+2\lambda(z+\epsilon z^{-1}),
 \qquad \lambda^2=sc/W,\qquad \epsilon=\operatorname{sign}(sc/W).
$$
Then $B=WA(2-A)$ by squaring, including the optional choice $W=\Delta<0$. The quadratic radical lies in the field of conductor $4NR$ and $A$ is real. Write $G_j$ for units modulo odd $j$ folded by sign, $K_j=\mathbb Q(\zeta_j)^+$, and $\pi$ for reduction to $G_d$.

Suppose a failure occurs without the stated return. Choose $h$ with $\chi(\pi h)\ne1$ as in [the outside comparison, §1](outside-pair.md#1-where-the-two-columns-come-from). Namely if $q\mid d$ use inertia at $q$, possible since $\chi$ has exact conductor $d$. Otherwise there is no odd valuation in $C_n$ since only $q$ could contribute one. Thus $hA/A$ and $hB/B$ have even valuations at all odd places. The argument above primes of $W$ is unchanged for negative $W$ since $W$ is odd, coprime to $c$, and $z+\epsilon z^{-1}$ is a unit there except at a prime-power level where its valuation one in the full original field is less than half that of $W$.

Let $V(j)$ be the negative sign bit of $hB/B$ at $j\in G_N$, and put $\eta_{a,x}=\zeta_a^x+\zeta_a^{-x}$. At conductor $d$, define
$$
 S(x)=[\eta_{d,x}<0],\qquad
 \tau(x)=[(x/29)=-1]\ \ (b=29),\qquad
 \tau(x)=[(x/7)(x/43)=-1]\ \ (b=43).
$$
Here $S$ uses the positive primitive root convention $\zeta_d=\exp(2\pi i/d)$. Both $\tau$ are additive bits on $G_d$. We use the three small computations
$$
 \sum_{x\in G_d}\chi(x)S(x)=0,\qquad
 \sum_{x\in G_d}\tau(x)\chi(x)S(x)\ne0,\qquad
 T_0=\sum_{x\in G_d}\chi(x)\operatorname{Tr}_{K_d}( \eta_{d,1}/\eta_{d,x})\bmod 2\ne0.
 \tag{1}
$$
In the last expression take each trace modulo two before weighting.

Pair $hB/B$ against every translate of the unit $\eta_{d,1}$ in $K_N$. All finite bits vanish, since $B\equiv1\bmod4$ at two and odd valuations are even. Thus for all $v\in G_d$,
$$
 \sum_{j\in G_N}V(j)S(v\pi j)=0 .
$$
Weight by $\tau(v)\chi(v)$ and sum over $v$. Changing variables to $x=v\pi j$ gives a constant term in $\tau(\pi j)$ that vanishes by the first equality of (1). The second reading therefore forces
$$
                   \sum_{j\in G_N}\chi(\pi j)^{-1}V(j)=0 .  \tag{2}
$$
This is the extra comparison. It uses the same unit for every external conductor.

## 2. Only the sum of the two columns matters

Use the real field of conductor $4NR$, indexing its automorphisms by units modulo $NR$ via the lifts fixing $i$. In **both** congruence classes use
$$
 U=t^{-1/2}\frac{1-it^2}{1-it},
$$
where $1/2$ is taken modulo $f$. This is the real unit of test B in the earlier proof. Let $\delta=0$ if $sc\equiv1\bmod4$ and 1 otherwise. The radical $\lambda/i^\delta$ belongs to the odd field since $W\equiv1\bmod4$. Take $\rho(x)=(x/R)\psi(x\bmod d)$ with $\rho(-1)=(-1)^\delta$. This is always possible using either the trivial character or the Legendre symbol at 7 for $\psi$. If $R=1$ and $\delta=0$ use [the internal argument](internal-pair.md) instead with the original $W$. For the optional $W$, $R=1$ implies that the original squarefree part of $c$ divides $N$ by coprimality, so the original argument still applies.

Otherwise $(\pi,\rho)$ on the units modulo $f$ is onto $G_d\times\{\pm1\}$. Its kernel lifts to a subgroup $H$ fixing $A$ by the rule of the outside comparison. Specifically, given $x\equiv a=\pm1\bmod d$, lift using $a\bmod N$ and $x\bmod R$. The action on $A-1$ is $a^\delta(x/R)(a/R)=\rho(x)$. On the whole group the map to $G_N\times\{\pm1\}$ by reduction and $\rho$ is onto with this same kernel.

Let $S_U$ be the sign bit of $U$ on the units modulo $f$. Sum $\chi(\pi x) S_U(x)$ on each of the two $\rho$ columns. The sum of the columns is zero. Indeed the norm to $K_f$ gives $\eta_{f,2}/\eta_{f,1}$ by pairing the two lifts. At each step removing $p\mid R$, the norm of $\eta_{ap,1}$ to $K_a$ is $\eta_{a,1}/\eta_{a,1/p}$. Multiply over the $p$th roots of $\zeta_a$ and omit the one imprimitive lift. Thus the norm down to $K_d$ is a product of translates of $\eta_{d,1}$ and their inverses. The first identity of (1) gives zero.

Write $u_0$ for the common column value. For each $v\in G_d$ use a lift with $\rho=+1$ and pair its translate of $U$ with $hA/A$. Sum the equations with weights $\chi(v)$. On the orbit labeled by $(j,\pm1)$ the weighted unit sign sum is $\chi(\pi j)^{-1}u_0$ by translation. The two sign bits of the quotient $hA/A$ at the two orbits over $j$ add to $V(j)$ since their product is $hB/B$. Hence (2) kills the entire real contribution. This step does not require $u_0=0$.

## 3. The binary reading survives

Apply [the local computation](outside-pair.md#2-the-reading-at-two) with the test B unit in both cases. In detail, pass to the full field by replacing $A$ with the relative norm of $1+2\lambda z$ modulo four. The quotient is a unit congruent to 1 modulo four and thus pairs trivially with units. The odd-field factor of $\lambda$ reduces to 1 modulo two, also after any conjugation. By [the ramification-two formula](split-four.md), the total dyadic bit for the conjugate of $A$ taking $z$ to $z^j$, against the chosen translate $vU$, is the full odd-field trace of the coefficient of $i$ in
$$
 i^\delta z^j\left(\frac{iX}{1+iX}+\frac{iX^2}{1+iX^2}\right)
 \pmod2,\qquad X=t^v,\quad i^2=1.
$$
For $\delta=1$ this coefficient is $z^j/\eta_{f,2v}$. For $\delta=0$ it is $z^j(1/\eta_{f,v}+1/\eta_{f,2v})$.

Trace first over the extra index factors. CRT replaces $z^j$ by $\mu(m)\zeta_d^{j/m}$, with $\mu(m)$ odd. Next, for $p\mid R$ and $a$ the remaining conductor after removing $p$, use
$$
 \operatorname{Tr}_{\mathbb Q(\zeta_{ap})/\mathbb Q(\zeta_a)}(1/\eta_{ap,x})
 \equiv 1/\eta_{a,x}+1/\eta_{a,x/p}\pmod2 .
$$
Indeed in characteristic two $1/(Y+Y^{-1})=u+u^2$ for $u=1/(1+Y)$. Over all $p$th roots of $T=\zeta_a^x$ the sum of $u$ is $1/(1+T)$ by the logarithmic derivative of $Y^p-T$ at 1. Remove the single imprimitive lift $\zeta_a^{x/p}$ to obtain the formula.

Finally trace from the full field at $d$ to its real part. This replaces $\zeta_d^{j/m}$ by $\eta_{d,j/m}$. For the term with denominator $\eta_{d,kv}$ the sum over $v$ weighted by $\chi(v)$ therefore gives $\chi(j/m)\chi(k)^{-1}T_0$ by changing variables to $kvm/j$. The weighted dyadic bit of $hA/A$ is consequently
$$
 \frac{\chi(\pi h)-1}{\chi(m)}\; T_0\prod_{p\mid R}(1+\chi(p))\,
 \begin{cases}
 1+\chi(2)^{-1}&\delta=0,\\
 \chi(2)^{-1}&\delta=1.
 \end{cases}
$$
This is nonzero by hypothesis. The odd and real sums vanished, contradicting Hilbert reciprocity.

## 4. Checks and scope

[The script](audit_column_derivative.py) computes (1) in $\mathbb F_8$ and independently repeats the trace computation at $f=5d$. It uses the expansion $1/(X+X^{-1})=X^3\sum_{k=0}^{(f-3)/2}X^{4k}$ modulo two for $X$ of order $f$. The Ramanujan sum $c_f(y)$ for $f=d$ or $5d$ is odd precisely if $7\mid y$, $49\nmid y$ and $\gcd(y,f/49)=1$. It also checks 72 recurrence examples at $Q=20$ using [the earlier checker](audit_outside.py).

Here are the values encoded by place values $1,2,4$ for $1,Z,Z^2$, before multiplying the dyadic term by the quotient factor $(\chi(\pi h)-1)/\chi(m)$. For $Q=20,m=1$, all four pairs of columns are **nonzero** and equal. Their shared value disappears by (2).

| $d$ | $T_0$ | $\tau$-weighted sign sum in (1) | $n$ | $U$ columns | dyadic term |
|---|---:|---:|---:|---:|---:|
|1421|3|1|1421|6, 6|5|
|1421|3|1|2842|4, 4|2|
|2107|2|1|2107|3, 3|3|
|2107|2|1|4214|2, 2|5|

The pairing and trace arguments work for other odd $d$ with the same character tests (1), exact conductor, $\chi(2)\ne1$ and an available $\psi$ of the required parity. The table does not establish existence for arbitrary $d$. If an external $p$ satisfies $\chi(p)=1$, this particular reading vanishes exactly. An extra repeated prime in $m$ kills the reading via $\mu(m)$. Neither observation implies a failure of the original witness claim.
