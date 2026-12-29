# Which Lucas and companion terms can detect a nonsquare?

**Proof draft for review.** Let $P>0$ and $Q\ne0$ be coprime integers with $P^2>4Q$. Suppose either **$P$ is even or $4\mid Q$**. Write $\alpha,\beta$ for the roots of $X^2-PX+Q$, $U_j=(\alpha^j-\beta^j)/(\alpha-\beta)$ and $V_j=\alpha^j+\beta^j$. Put
$$
 A_n=\Phi_n(\alpha,\beta), \qquad
 \kappa=[P\text{ even and }Q\equiv1\bmod4].
$$
Here $\Phi_n(X,Y)$ is homogeneous. Let $N$ be odd with at least two distinct prime divisors. Allow arbitrary multiplicities. The Jacobi symbols of **all** $U_j$ against $A_N$ at $N\nmid j$ are determined by just one Legendre symbol per distinct prime of $N$. All the $V_j$ at those subscripts have symbol one.

[Granville, Corollaries 6.3–6.4](https://arxiv.org/abs/1212.6306) already give the answer for $(j,N)=1$. We address the lost information at a common factor. The proof uses those same corollaries on sampled sequences. No priority claim is made.

## The table

For $\ell\mid N$ prime put $m=N/\ell^{v_\ell(N)}$ and set
$$
 b_\ell=\left(\frac{A_m\,\Phi_m(1)^\kappa}{\ell}\right).
$$
Here $\Phi_m(1)=p$ for $m$ a power of a prime $p$, and 1 otherwise. For $j>0$ put $v=N/\gcd(j,N)$. For $v>1$,
$$
 \left(\frac{U_j}{A_N}\right)=
 \begin{cases}
 b_\ell & v \text{ is a power of a prime }\ell,\\
 1 & v \text{ has at least two prime divisors},
 \end{cases}
 \qquad \left(\frac{V_j}{A_N}\right)=1. \tag{1}
$$
For $v=1$, the $U$ symbol is zero if $A_N>1$ and one otherwise. The $V$ symbol is $(2/A_N)$, which is negative precisely for squarefree $N$ and $Q\equiv4\bmod8$.

For $P=2,Q=-1,N=15$, we have $A_3=5,A_5=29$ and $A_{15}=1345$. The two entries are $b_3=(29/3)=-1$ and $b_5=(5/5)=0$. The zero detects the return of 5. The minus sign alone does not exclude five times a square. In applying a test one must compare with the actual candidate square class, including the old prime.

![At N equal to 15, positions coprime to 15 give plus, multiples of 3 give zero, and multiples of 5 give minus before the endpoint.](jacobi-table.svg)

## 1. First cancel the common subscript

For $c\mid N$ with $v=N/c>1$ and $(r,v)=1$, write $T_r(c)=U_{cr}/U_c$. We show
$$
 \left(\frac{T_r(c)}{A_N}\right)=1. \tag{2}
$$
For use at a smaller level, if instead $N$ is a power of $p$ and $r$ odd, the answer is $(r/p)^\kappa$.

First let $r$ be odd. Factor
$$
 A_N=\prod_{a\mid c,\ (a,v)=1}
     \Phi_v(\alpha^{c/a},\beta^{c/a})^{\mu(a)}. \tag{3}
$$
Indeed $\Phi_v(X^c,Y^c)$ is the product of $\Phi_{vt}(X,Y)$ over $t\mid c$ with $(c/t,v)=1$, by the exact order of a root after taking its $c$th power. Inverting over the part of $c$ prime to $v$ gives (3).

At the factor indexed by $a$, put $d=c/a$. Then $T_r(c)T_a(d)=T_{ar}(d)$. Both terms on the right and in the denominator are coprime to the displayed factor, since $a,ar$ are prime to $v$ and $T_j(d)$ is the Lucas sequence of coefficients $V_d,Q^d$ at $j$. This uses strong divisibility, or directly the nonzero symbols below. The sampled parameters are coprime, the trace is positive and the discriminant is positive. As $d$ is odd they preserve the hypotheses and $\kappa$. All cyclotomic factors here are positive odd integers, by the real roots and the recurrence modulo two.

Use Granville’s corollaries with $b=V_d$ and additive coefficient $-Q^d$. At an odd subscript $x$ prime to $v$, they give symbol 1 when $v$ has at least two distinct prime factors and $(x/p)^\kappa$ when $v$ is a power of $p$. This also holds for $x=1$. Therefore the ratio has symbol 1 in the first case and $(r/p)^\kappa$ in the second. In the latter case the identical contributions cancel when $c$ has a prime outside $v$, since an even number of squarefree $a$ then occur. Otherwise $N$ is a prime power and just $a=1$ occurs. Negative Möbius powers pose no division issue since the symbols are nonzero.

For mixed $N$ and even $r$ use
$$
 T_{r+v}(c)=U_{N+1}T_r(c)-Q(U_N/U_c)U_{cr-1}.
$$
The second term is divisible by $A_N$, and $(U_{N+1}/A_N)=1$ by Granville since $N+1$ is prime to $N$. This proves (2). With $j=cr$ and $c=\gcd(N,j)$, (2) leaves just $(U_c/A_N)$. Also $V_j T_r(c)=T_{2r}(c)$, proving the companion assertion off the multiples of $N$.

## 2. Recover what was cancelled

For any odd $d>1$, $A_d\equiv1\bmod4$ unless $d=p^k$, in which case
$$
 A_d\equiv(-1)^{\kappa(p-1)/2}\pmod4.
$$
Indeed for odd $w$, $U_w\equiv1\bmod4$ when $4\mid Q$, and $U_w\equiv(-Q)^{(w-1)/2}\bmod4$ for even $P$. Apply Möbius inversion and use $\sum_{w\mid d}\mu(d/w)(w-1)=\varphi(d)$. In particular $A_N\equiv1\bmod4$.

Take $1<d\mid c$ and put $w=N/d$. We compute $(A_d/A_N)=(A_N/A_d)$ including zero. Expand (3) with $c=d,v=w$. The term $a=1$ reduces modulo $A_d$ to
$$
 \Phi_w(1)\,U_{d+1}^{\varphi(w)}
$$
because $\alpha^d=\beta^d=U_{d+1}$ modulo $U_d$. The last factor is a square unit. For $a>1$ each factor in (3) expands as
$$
 \Phi_w(\alpha^{d/a},\beta^{d/a})
   =\prod_{t\mid w} T_t(d/a)^{\mu(w/t)} .
$$
Here $(a,t)=1$. By §1 at level $d$ the symbols modulo $A_d$ are units and all one if $d$ is mixed. If $d=p^k$, only $a=p$ can contribute among $a>1$, and only when $p\nmid w$. The extra symbol is then $(\Phi_w(1)/p)^\kappa$, by multiplying $(t/p)^\kappa$.

Thus if $w$ has two distinct primes the answer is one. If $w=\ell^f$, we obtain $(\ell/A_d)$ with an extra $(\ell/p)^\kappa$ when $d=p^k$ and $p\ne\ell$. Quadratic reciprocity and the residue modulo four just computed combine these into
$$
 \left(\frac{A_d\,\Phi_d(1)^\kappa}{\ell}\right).
$$
The case $d$ a power of $\ell$ cannot arise since $N$ is mixed.

Only $v=\ell^e$ can therefore give nontrivial factors in $U_c=\prod_{1<d\mid c}A_d$. They have $d=m\ell^j$ with $0\le j\le v_\ell(N)-e$. The term $j=0$ gives $b_\ell$. For $j>0$ the reduction $A_{m\ell^j}\equiv A_m^{\varphi(\ell^j)}\bmod\ell$ gives one unless $b_\ell=0$, in which case the entire product is already zero. This proves (1).

## 3. At multiples of the index

For $j=Nk$, $V_j\equiv2U_{N+1}^k\bmod A_N$, so the symbol is $(2/A_N)$. When $4\mid Q$, $U_w\equiv1-Q\bmod8$ at every odd $w\ge3$, by keeping the first two terms in the recurrence polynomial. The missing $w=1$ term therefore leaves $A_N\equiv1-Q\bmod8$ for squarefree $N$, and 1 otherwise. For even $P$, expanding instead in $P^2$ gives
$$
 U_w\equiv(-Q)^{(w-1)/2}\left(1+P^2\frac{w^2-1}{8}\right)\pmod8
$$
for odd $w$. Indeed the coefficient before removing the factor $(-Q)^{(w-1)/2}$ uses $\binom{(w+1)/2}{2}$, and multiplication by any odd unit leaves $P^2$ unchanged modulo 8. Inverting gives $A_N\equiv1\bmod8$ since $\varphi(N)/2$ is even and $\sum_{w\mid N}\mu(N/w)(w^2-1)=\prod_{p^j\parallel N}p^{2j-2}(p^2-1)$ is divisible by 64.

## Scope

The [integer audit](jacobi-table.py) tests 281,384 pairs of symbols across 68 sequences, including 54,264 with repeated factors in $N$ and 704 negative companion symbols. Run Python 3.10+ with SymPy. The multiples of $N$ exposed a false initial extension of the constant companion rule. The table describes these specific Jacobi tests. It does not classify all unit characters, prove a density statement or settle the existence of a witness.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments, calculations and writing. This paper proof awaits independent review.
