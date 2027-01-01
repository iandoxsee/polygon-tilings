# The sharp linear cutoff for a prime residual parameter

[Joint bound](joint-bound.md) · [Table and definitions](joint-audit.md) · [Checks](check_linear.py)

**Proof draft.** These results concern the parity tests in the table. Their application to Lucas sequences uses the arithmetic reduction of the joint bound.

Write $b=2^aN$, $N$ odd, $D=D_0/\gcd(D_0,N)$, $D_0$ odd squarefree, and put $c_*=1$ in types 0,1 and $c_*=2$ in type 2. Assume $b>30$. For $N=1$ assume also $D_0>30$.

* For $N=1$, passing the alternate test implies $b\le c_*(D_0+1)$ for **every** $D_0$.
* For $N>1$ and $D$ prime, passing (2) of the joint bound implies
  $$                    b\le c_*(D+1).                               \tag{1}$$
  There is no squarefreeness hypothesis on $N$. This allows $D_0$ to have arbitrarily many primes shared with $N$.

With the earlier $D=1$ exclusion this proves the observed bound for every prime $D_0>30$. It is sharp for the tests. At each prime $D_0=p>30$, $b=c_*(p+1)$ passes in each type. We do not assert that any endpoint is a failure of the Lucas witness property. For composite $D$ see the [squarefree proof](squarefree-linear.md) and the [prime-power criterion](linear-orbits.md). The general mixed case remains open.

## 1. Odd part present, one residual prime

Assume $N>1$, $D=p$ prime. Work over the algebraic closure of the binary field, using least nonnegative residues. Put $U_{k,E}(x)=x^k/(1+x^E)$ for $0\le k<E$. Summing over the primitive $p$th roots gives
$$
 B_k(x)=U_{k,E}(x)+U_{k/p\bmod E,E}(x^p).                              \tag{2}
$$
Indeed summing over **all** $p$th roots keeps only exponents divisible by $p$ in the geometric series. Remove the term of order one. This proves a rational function identity with no poles at primitive $N$th roots.

Let $R$ be the product of the primes $r$ with $r^2\mid N$. For $R=1$ the joint Fourier filter (3) gives $B_k(x)=C$ at all primitive $x$, with the same bit $C$ for all allowed $k$. For $R>1$ it gives
$$
       \sum_{\eta^R=1}\eta^{-j}B_k(x\eta)=0,\qquad (j,R)=1.            \tag{3}
$$
Indeed on the $R$th roots, the earlier filter annihilates the function $\eta\mapsto B_k(x\eta)$ by a product of differences, one translation by a primitive $r$th root minus identity for each $r\mid R$. Every $x\eta$ is still primitive of order $N$. At frequency $j$ each multiplier is nonzero.

For $a\ge2$ in types 0,1 and $a\ge3$ in type 2, the list consists of all odd $k<E$ with $E=2^a/c_*\ge4$. Add the two rows $k,k+E/2$. This replaces $E$ by $E/2$ in (2) because $p$ is odd, and kills the shared constant $C$. Repetition ends at $E=2,k=1$. In the remaining cases the single row of (2) already involves one of
$$
     f_0(x)=1/(1+x),\qquad f_1(x)=x/(1+x^2)=f_0(x)+f_0(x)^2
$$
and its value at $x^p$, up to a common Frobenius power. Indeed $k=0$ gives a power of $f_0$ and $k=E/2$ gives one of $f_1$. In (3) squaring permutes unit frequencies by doubling. The single-row cases always have $b\le2c_*N$.

## 2. Recovering the sign modulo the odd part

### Squarefree $N$

Here $f_i(x)+f_i(x^p)=C$ for every primitive $x$. In the folded case $C=0$. For $f_0$ either constant gives $p\equiv\pm1\bmod N$ by $f_0(x^{-1})=1+f_0(x)$ and injectivity. For $f_1$ the constant zero gives it as $f_1(x)=1/(x+x^{-1})$.

The remaining possibility $f_1(x)+f_1(x^p)=1$ requires $N\le15$. This suffices because single rows involving $f_1$ have $a\le1$, and $b>30$. Write $\delta=f_0(x)+f_0(x^p)$, so $\delta^2+\delta=1$ and $\delta$ is a primitive cube root.

If $3\nmid N$, use the same argument at $x^3$. The identity
$$ f_0(x^3)=f_0(x)+1+1/(f_1(x)+1) $$
shows that the two corresponding cube roots differ by $1/(f_1(x)(f_1(x)+1))$. The denominator is nonzero as $x$ does not have order three. Thus the difference is one, giving $f_1(x)^2+f_1(x)+1=0$. Then $x+x^{-1}$ is a primitive cube root, so $x\in\mathbb F_{16}$ and $N\mid15$.

If $3\mid N$, squarefreeness gives a primitive cube root $\omega$ such that $\omega x$ is also primitive of order $N$. For some primitive cube root $\delta'$ we thus have
$$
 T_{\delta'}(\omega x)=\omega^p T_\delta(x),\qquad
 T_d(X)=1+\frac{1+X}{1+d(1+X)}.
$$
This follows by solving $f_0(x^p)=f_0(x)+\delta$. The two rational functions are distinct since their values at zero and infinity have products $1$ and $\omega^{2p}$ respectively, with $3\nmid p$. Clearing denominators gives a nonzero polynomial of degree at most two over $\mathbb F_4$, so again $N\mid15$.

### Nonsquarefree $N$

Here $R>1$ and $R\mid N/R$. The coefficient of $U_{k,E}(x\eta)$ in (3) equals
$$
           x^h/(1+x^{ER}),\qquad
           0\le h<ER,\quad h\equiv k\bmod E,\quad h\equiv j\bmod R.
$$
This follows from the finite geometric sum of length $R$. For the second term in (2), replace $h$ by $h'=h/p\bmod ER$ and $x$ by $x^p$. Dividing the two equal nonzero coefficients gives
$$
                  h-ph'\equiv A\bmod N                                \tag{4}
$$
with $A$ independent of $h$. For $f_0$ use $E=1$ with $h$ the units modulo $R$. For $f_1$ use $E=2$ with $h$ the units modulo $2R$.

For $E=1$ send $h$ to $2h-r(h)R$ with $r(h)=\lfloor2h/R\rfloor\in\{0,1\}$. For $E=2$ send $h$ to $2h+(1-2r(h))R$ with $r(h)=\lfloor h/R+1/2\rfloor\in\{0,1,2\}$. These maps preserve the respective sets, commute with $h\mapsto h'$ and have slope two on each label. Comparing (4) before and after the map gives
$$
                   r(h)-p r(h')=\text{constant}\pmod{N/R}
$$
since $2$ is a unit there. All labels occur, except for $E=2,R=3$ when there are just two units and the permutation is already identity or reflection. Indeed in the three-label case $R\ge5$ use $1,R-2,2R-1$. As $N/R\ge R$, the labels are distinct modulo $N/R$. Hence $r(h')$ is a permutation of $r(h)$. It commutes with reflection $h\mapsto ER-h$, so it either fixes or reverses the labels.

After a possible reflection, the two orbits have identical labels for ever. Their distance doubles at every step and stays bounded, so their initial values coincide. Thus $h'=h$ for every $h$, or $h'=ER-h$ for every $h$. In (4) subtract the choices $h=1,2$ when $E=1$. For $E=2$ take differences from $h=1$ at $h=2R-1$ and $R+2$. The two differences $2R-2,R+1$ have greatest common divisor dividing four. This proves $p\equiv\pm1\bmod N$.

## 3. The same sign at the power of two

For a single row, oddness gives $2N\mid p\mp1$ for the sign just found, proving (1). Return to the full odd list with $E\ge4$. Write $s=p$ or $-p$, chosen so that $s\equiv1\bmod N$. We can use $s$ instead of $p$ in (2) because all $k$ are nonzero and $U_{E-k,E}(x^{-1})=U_{k,E}(x)$.

If $R=1$, (2) gives
$$
                 x^k+x^{k/s\bmod E}=C(1+x^E).
$$
If $C=1$, comparison at $x^{-1}$ shows the two exponents on the left sum to $E\bmod N$. The two powers therefore have sum $1+x^E$ and product $x^E$, so each is $1$ or $x^E$. Every odd $k<E$ must then be $0$ or $E\bmod N$. This fails for $E\ge8$ by $k=1,3,5$, distinct modulo odd $N>1$. For $E=4$ the two values $1,3$ would require $N=3$, giving $b\le24$. Thus $C=0$ and $k/s\bmod E\equiv k\bmod N$ throughout.

For $R>1$ coefficient comparison in §2 at the full list gives $h/s\bmod ER\equiv h\bmod N$ for every odd $h$ coprime to $R$, as now the two denominators agree. In either case take $h=1+2Rt$ for $0\le t<E/2$. Then $h/s\bmod ER=1+2Rt'$ and $t\mapsto t'$ is an affine permutation modulo $E/2$ preserving each residue modulo $N/R>1$. Its successive differences as ordinary integers are either a fixed step or that step minus $E/2$. Both cannot occur, as each must equal one modulo $N/R$. Hence it is an arithmetic progression permuting the whole interval and the step is $1$ or $-1$. The latter is impossible modulo odd $N/R>1$. Thus $t'=t$ and $s\equiv1\bmod ER$ by taking $t=0$. In particular $EN\mid s-1$, proving (1).

## 4. Pure powers of two for every squarefree parameter

Here $M=\operatorname{lcm}(3,D_0)$, $E=b/c_*\ge16$. For odd $0<k<E$ take $v=-k/M\bmod E$, $i=(k+Mv)/E\in[1,M]$. Ramanujan parity from the [audit](joint-audit.md) gives
$$
 G_E(k)=G_1(i)=G_1(0)+\sum_{d\mid M}\lfloor(i-1)/d\rfloor
 =G_1(0)+\sum_{d\mid M}\lfloor dv/E\rfloor \pmod2.
$$
Indeed $i-1<Mv/E<i$, so we can replace $i-1$ by $Mv/E$, then reverse divisors. The last sum is periodic modulo $E$ because $\sum_{d\mid M}d$ is even.

Let $u(v)=\lfloor v/E\rfloor\bmod2$ on odds modulo $2E$ and $T_d u(v)=u(dv)$. Replacing $v$ by $3v$ in the alternate test gives
$$
                 (1+T_3)\prod_{p\mid M,\ p\ {\rm prime}}(1+T_p)u
                              \quad\text{is constant}.                \tag{5}
$$
This is equivalent to
$$
               1+\sum_{p\mid M,\ p\ {\rm prime}}w_p\ \ge E/4,\qquad
               w_p=2^{\max(v_2(p-1),v_2(p+1))-2}.                     \tag{6}
$$

Indeed each odd $d$ is $\pm5^{j_d}$ modulo $2E$, $0\le j_d<E/2$, by $v_2(5^m-1)=2+v_2(m)$ from repeated squaring. On $u_i=u(5^i)$ a negative sign adds one, since $u(-v)=1+u(v)$. Such constants cancel in (5) as there are at least two factors, and the product takes the same value at opposite arguments. With $S$ the forward shift, (5) asks if the product of $1+S^{j_d}$ applied to $u_i$ is constant. Write $\partial=1+S$. Then
$$
                \partial^{E/4}u_i=u_i+u_{i+E/4}=1
$$
as $5^{E/4}\equiv1+E\bmod 2E$. Thus $\partial^{E/4+1}u=0$, and no smaller power than $E/4$ produces a constant. For $j_d>0$, $1+S^{j_d}$ is $\partial^{w_d}$ times an invertible operator, since $2^{v_2(j_d)}=w_d$ and the remaining polynomial in $S$ equals one at $S=1$ while $\partial$ is nilpotent on sequences of period $E/2$. For $j_d=0$ the factor vanishes and $w_d\ge E/2$. This proves (6) since $w_3=1$.

For composite $D_0>30$ it follows that
$$
 E\le 8+\sum_{p\mid D_0,\ p\ {\rm prime}}(p+1)\le D_0+1.
$$
The second inequality holds for two distinct odd primes of product at least 21 by $(p-1)(q-1)\ge 10$. Multiplying by any new prime preserves it. For three or more primes start with the largest two. For $D_0=p$ prime, (6) gives $E/4\le2+w_p$. When $E\ge32$ this forces $w_p\ge E/4$ by dyadic rounding, hence $E\mid p\pm1$. When $E=16$ the bound is immediate.

## 5. Sharpness

At $D_0=p>30$ prime, set $b=c_*(p+1)$. For $N=1$ use (6) directly. Otherwise $p\equiv-1\bmod N$. For a full list we also have $p\equiv-1\bmod E$, so the two terms of (2) cancel. For a single row the $f_1$ terms cancel and the $f_0$ terms sum to one. Thus the original trace on unit frequencies is constant, since the sum of $x^j$ over primitive $x$ is independent of unit $j$. These endpoints also meet the previous joint size bounds.
