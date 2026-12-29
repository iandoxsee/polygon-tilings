# A large repeated part with complex roots

**Proof draft.** Fix nonzero coprime integers $P,Q$ with $\Delta=P^2-4Q<0$ and nontorsion characteristic-root ratio. Let $U_0=0$, $U_1=1$ and $U_{j+2}=PU_{j+1}-QU_j$. The roots $\alpha,\beta$ are conjugates with common modulus $\sqrt Q$, where $Q>1$. A witness first divides $U$ at the given positive index, outside $\Delta$, and occurs there to odd order. Write
$$
 C_n=\Phi_n(\alpha,\beta),\qquad m=\operatorname{rad}(n),\qquad t=n/m .
$$

**Proposed theorem.** For some constant $C=C(P,Q)$ and every sufficiently large $n$ satisfying
$$
 t\ge C\varphi(m),
$$
there is a witness except possibly at returns of the following specific type. The index has at least two distinct odd prime factors. Its largest prime $q$ occurs with exponent $a\ge2$, and $H=n/q^a$ is the first index at which $q$ divides $U$. Moreover
$$
 q\nmid PQ\Delta,\qquad H\mid q-\left(\frac{\Delta}{q}\right),\qquad
 C_n=\left(\frac{\Delta}{q}\right)q Y^2. \tag{1}
$$
In particular, there is **no** exceptional case when $H>q+1$. For example $(pr)^3$ with odd primes $p<r<p^3-1$ works for all sufficiently large $p$. In combination with the [real-root proof](balanced-pade.md) this gives the same sufficient condition for either sign of the discriminant.

**How numerous can exceptions be?** There are $\gg\sqrt X$ indices at most $X$ in the stated range. For every fixed $\varepsilon>0$, at most $O_\varepsilon(X^{3/10+\varepsilon})$ of them can lack a witness. For $k\ge3$ call an integer $k$-full if all its prime exponents are at least $k$. Among $k$-full integers at most $X$ the exceptional count is
$$
 O_k\left(X^{(k+1)/(k(2k+1))}\right).
$$
For cube-full integers this is $O(X^{4/21})$, compared to at least $\lfloor X^{1/3}\rfloor$ cubes. Constants may depend on the sequence. These are density statements within the specified families only.

The [prime-power](linear.md) and [two-exponent](mixed-binary.md) drafts already handle indices with at most one distinct odd prime divisor for complex roots. The new point concerns **mixed odd support**. We rule out both signs of an ordinary square. The extra factor $q$ in (1) is a genuine limitation.

![Each prime power in Q contributes one indivisible weight.](complex-pade.svg)

## 1. Replacing the real place

Put $K=\mathbb Q(\alpha)$ and $z=(\beta/\alpha)^t$. Use the product formula with finite absolute values $|x|_{\mathfrak q}=(N\mathfrak q)^{-v_{\mathfrak q}(x)}$ and squared modulus at the complex place. The ideals of $\alpha$ and $\beta$ are coprime since a common prime would divide both $P$ and $Q$. Each rational prime $l\mid Q$ thus splits, with one prime above it dividing $\beta$ and the other dividing $\alpha$. In particular the places where $|z|_v<1$ have
$$
 -\log|z|_v=t w_v,\qquad w_v=v_l(Q)\log l,\qquad W=\sum_v w_v=\log Q ,
$$
where the sum is over these small places. The places where $|z|_v>1$ have opposite logarithms. At the complex place $|z|_v=1$.

Each subset weight is $\log u$ for a **unitary** divisor $u$ of $Q$, meaning $u>0$, $u\mid Q$ and $\gcd(u,Q/u)=1$. No subset weighs exactly $W/2$, since $u=Q/u$ and coprimality would imply $Q=1$. At $Q=25$ the prime 5 contributes the full weight, with no option to give half to each sign.

## 2. No positive square

Take $m>2$, let $d=\varphi(m)$ and $F(X)=\Phi_m(X,1)$. If $C_n=Y^2$ then
$$
 y=Y/\alpha^{td/2}\in K,\qquad y^2=F(z).
$$
Use the integer polynomials in [the balanced Padé construction, §1](balanced-pade.md). Its small-coefficient construction applies since the roots of $F$ are simple of modulus one. At each small place $f=\sqrt F$, with constant coefficient one, converges at $z$ for large $t$ and equals $\pm y$ there. A sign $\sigma$ matches at places of total weight at least $W/2+\delta$ for fixed $\delta>0$ by §1.

Choose $r\ge d$, $0<\eta<1/2$ and $s=\lfloor(2-\eta)r\rfloor$. For the resulting $A,B$ of degrees at most $r$, the finite-place estimates there give a total logarithmic contribution of at most $-st(W/2+\delta)+O(r)$ at the small places for $A(z)-\sigma yB(z)$, if nonzero. At the large places $|y|_v\le |z|_v^{d/2}$, so the contribution is at most $(r+d/2)tW$. All other finite places contribute at most zero. Since $|z|=1$ in the usual complex modulus and $|F(z)|\le 2^d$, the complex place contributes $O_\eta(r)$. Thus
$$
 0\le t\big((r+d/2)W-s(W/2+\delta)\big)+O_\eta(r).
$$
As in that construction, take $\eta$ sufficiently small and $r$ a sufficiently large fixed multiple of $d$ to make this impossible for large $t$.

Hence $A^2-FB^2$ vanishes at $z$. It is a nonzero integer polynomial with coefficient sizes at most $\exp(O_\eta(r))$. The primitive minimal polynomial of $z$ is
$$
 Q^t X^2-(\alpha^{2t}+\beta^{2t}) X+Q^t.
$$
Indeed the middle coefficient is prime to $Q$ by the recurrence, and $z$ differs from its conjugate $1/z$ by nontorsion. Gauss's lemma forces the leading coefficient of $A^2-FB^2$ to be divisible by $Q^t$, impossible for $t\ge C d$ with $C$ sufficiently large.

## 3. How to force the sign

Assume at least two distinct odd primes divide $n$. At each prime $l\mid C_n$ the reduced root ratio is defined and has order $n/l^{v_l(n)}$ by [cyclotomic reduction](return-rank.md#1-locate-the-old-factor). This order divides $l-1$ or $l+1$. For $l\nmid n$ it is $n$, and $l$ first divides $U$ there outside $\Delta$, with the same valuation in $C_n$ and $U_n$. Under failure the product of all such prime powers is $Y^2$ with
$$
 Y^2\equiv 1\pmod n
$$
since each prime is $\pm1$ modulo $n$.

Two cannot be an index prime dividing $C_n$ since the odd part exceeds three. An odd index prime $q$ in $C_n$ has order $H=n/q^{v_q(n)}>2$, so it avoids $PQ\Delta$ and first occurs at $H$. By Frobenius
$$
 H\mid q-\left(\frac{\Delta}{q}\right).
$$
This makes $q$ the unique largest prime of the index, since $q+1$ is even. It occurs in $C_n$ to exponent one by the [local lifting argument](return-rank.md#1-locate-the-old-factor), which uses only unramifiedness and odd characteristic here. Thus under failure $C_n$ is either $\pm Y^2$ or $\pm qY^2$.

Choose any odd $l\mid n$ not dividing $C_n$, possible because there are at least two odd index primes. Write $n=l^j D$ with $l\nmid D$. Then $D>1$ and
$$
 C_n=\frac{\Phi_D(\alpha^{l^j},\beta^{l^j})}
 {\Phi_D(\alpha^{l^{j-1}},\beta^{l^{j-1}})}
 \equiv 1\pmod l.
$$
Indeed the two values are congruent modulo $l$ by Frobenius and symmetry. The denominator vanishes modulo $l$ precisely for reduced ratio of order $D$, which would force $l\mid C_n$. If $l\mid Q$ the denominator is a unit directly.

In fact, without assuming failure, all non-index primes in $C_n$ are $\pm1$ modulo $n$. Thus $C_n\equiv1\bmod n$ when there is no return, and $C_n/q\equiv(\Delta/q)\bmod n$ in the return case, because reduction at $l$ fixes which of the two signs occurs.

This rules out $-Y^2$. In the return case $l\mid H$, so the sign of $qY^2$ is forced to be $(\Delta/q)$ by the displayed divisibility of $H$. Finally if $a=1$, then $t=H/\operatorname{rad}(H)\le q+1$ while $\varphi(m)\ge q-1$. Taking $C>2$ rules this out.

The [quarter-turn argument](old-turn.md) removes some of these remaining returns using a condition on the order of two.

## 4. Counting the possible returns

First, the stated range contains every multiple $2^{2B}j^2$ for a sufficiently large fixed $B$, since $m\le 2j$ there. This proves the lower bound on its size. Likewise every sufficiently large $k$-full integer for $k\ge3$ belongs to the range, by $m^k\le n$.

At fixed $H$ we can count the possible primes $q$ in (1) two ways. They divide the nonzero $U_H$, so their number is $O(H)$ by the exponential bound on $|U_H|$. Also $q\equiv\pm1\bmod H$ and $q\le(X/H)^{1/a}$. A possible return has $q\ge H-1$ with $H\ge3$, and thus $X^{1/a}/H^{1+1/a}\ge 1/2$. Counting integers in the two progressions therefore gives a bound with no additive constant. Together the bounds give
$$
 \#\{q\}\ll\min\big(H,X^{1/a}H^{-1-1/a}\big). \tag{2}
$$

If the number of eligible $H\le Y$ is $O(Y^\theta)$ for some $0<\theta\le1$, split (2) at $R=X^{1/(2a+1)}$. The part below $R$ is $O(R^{1+\theta})$. Above $R$, use the second bound in dyadic intervals $[2^jR,2^{j+1}R)$. The resulting geometric ratio is $2^{\theta-1-1/a}$, so the total at exponent $a$ is
$$
 O\big(a X^{(1+\theta)/(2a+1)}\big).
$$
Only $O(\log X)$ exponents occur. On summing from any fixed minimum exponent, its first term dominates because all the others have a strictly smaller exponent of $X$.

For $k$-full numbers we have $a\ge k$ and $H$ is $k$-full, so take $\theta=1/k$. Indeed a $k$-full integer can be written $b^k\prod_{i=1}^{k-1} c_i^{k+i}$ by separating prime exponents according to their residues modulo $k$. Summing the bound for the number of choices of $b$ gives $O_k(Y^{1/k})$ since every series $\sum_{c\ge1} c^{-1-i/k}$ converges.

For the full stated range, $a\ge3$ contributes $O(X^{2/7})$ even with $\theta=1$. When $a=2$, put $u=\operatorname{rad}(H)$. Then $m=qu$ and the range condition gives $H\ge C(1-1/q)u\varphi(u)$. Consequently $u\ll_\eta H^{1/2+\eta}$ for each $\eta>0$, by the elementary $\varphi(u)\gg_\delta u^{1-\delta}$ for any $\delta>0$ (use $1-1/p\ge p^{-\delta}$ for all sufficiently large primes). To count such $H$, observe that
$$
 \sum_{h\ge1} \frac{1}{h^\eta\operatorname{rad}(h)}
 =\prod_l\left(1+\frac1{l(l^\eta-1)}\right)<\infty
$$
with product over primes. Each eligible $H\le Y$ contributes $\gg_\eta Y^{-1/2-2\eta}$, so use $\theta=1/2+2\eta$ with $\eta$ sufficiently small. This proves the stated bounds.

Proving that these returns have witnesses would remove the last qualification in this range.

## 5. A separate test at the preceding return

The factor $q$ in (1) prevents the original square-root expansion at zero from starting at one. There is a different place to start. At the preceding return, the top factor is $\pm q$ times an explicit square **modulo** the previous one.

More precisely fix $0<\epsilon<1/2$ and retain the mixed return notation in (1). Put
$$
 b=\operatorname{rad}(H),\quad g=\varphi(b),\quad
 t=(H/b)q^{a-1},\quad M=\Phi_b(\alpha^t,\beta^t).
$$
Thus $M$ is the product of the cyclotomic factors at $H,Hq,\ldots,Hq^{a-1}$. For some sufficiently large $C_1=C_1(P,Q,\epsilon)$, a witness follows if
$$
 t\ge C_1 q(g+\log q)
$$
and there is a prime $l\nmid 2bqQ\Delta$ with
$$
 v_l(M)\log l\ge(1/2+\epsilon)\,g t\log Q/2. \tag{3}
$$
More generally let $M_0$ be the largest positive divisor of $M$ prime to $2bqQ\Delta$. It suffices that for **every** unitary divisor $u$ of $M_0$,
$$
 \log\max(u,M_0/u)\ge(1/2+\epsilon)\,g t\log Q/2.
$$
Condition (3) implies this because a whole prime power must be assigned to one side. The right scale comes from $|M|\le 2^g Q^{tg/2}$. This is a sufficient test. We do not assert that such a large prime power must exist.

### A rational expansion at all primitive roots

Put $G=\Phi_b(X,1)$, $F=\Phi_{bq}(X,1)$, $d=(q-1)g$ and $\chi=(\Delta/q)$. At any primitive $b$th root $\zeta$, differentiation in $F(X)=G(X^q)/G(X)$ gives
$$
 F(\zeta)=q\zeta^{q-1}G'(\zeta^q)/G'(\zeta)
 =\begin{cases}q&\chi=1,\\-q\zeta^{-g}&\chi=-1.\end{cases}
$$
Indeed $q\equiv\chi\bmod b$ and $G$ is reciprocal. Take $k=0$ or $g/2$ in the two cases respectively. Thus
$$
 R(X)=X^{2k} F(X)/(\chi q)\equiv1\pmod G.
$$
If (1) holds, $y=z^kY/\alpha^{td/2}$ satisfies $y^2=R(z)$, where $z=(\beta/\alpha)^t$ as above.

The branch $f=\sqrt R$ taking value one at each root of $G$ is defined modulo $G^s$ by truncating the binomial expansion in $R-1$ after $s$ terms. At every place above $l$, $|G(z)|_v<1$ since $G(z)=M/\alpha^{tg}$, and $f(z)$ converges and equals $\sigma y$ for one sign $\sigma$. For each $l\mid M_0$ the sign is the same at **all** places above $l$. To see this, $y$ reduces to $\pm1$ and its conjugate divided by itself is $z^{-(2k+d/2)}$. The exponent is divisible by $b$ since it equals $(q-\chi)g/2$ and $g$ is even. Thus $z^b\equiv1$ at these places makes both reductions agree, including in the split case.

### Small approximants

For $0<\eta<1/2$, take $r\ge qg$ and $s=\lfloor(2-\eta)r/g\rfloor$. We claim there are integer polynomials $A,B$ of degrees at most $r$, not both zero, such that
$$
 A-B f\equiv0\pmod{G^s},\qquad
 \log\max(1,\|A\|_\infty,\|B\|_\infty)\ll_\eta r+s\log q,
$$
where the norms bound the coefficients. This requires $sg$ linear equations. The denominator of each coefficient of $X^i f\bmod G^s$ divides $(4q)^s$ for $0\le i\le r$, by the binomial expansion and monic division. We give the size argument since the unreduced expansion can have much larger coefficients.

At each root $\zeta$ consider the disk of radius $\rho=q^{-10}$. We may take $q$ large, since bounded $q$ bounds $H$ and such fixed supports are already covered. All roots of $F$ are at distance at least $4/(bq)$ from $\zeta$, by spacing of the $bq$th roots of unity. Other roots of $G$ are at distance at least $4/b$. As $b\le q+1$, multiplying the linear factors bounds $|R|$ by an absolute constant in the disk, using $R(\zeta)=1$. There are no zeros, so the analytic branch is bounded there. Also
$$
 \left|\frac{X-\zeta}{G(X)}\right|\le 2/|G'(\zeta)|\le \exp(O(g)).
$$
The first inequality follows by the same spacing bound on the other factors. For the second use
$$
 G(X)=\prod_{u\mid b}(X^u-1)^{\mu(b/u)}.
$$
At $\zeta$ the factor with $u=b$ gives derivative of modulus $b$ and each other factor has modulus between $4/b$ and 2 before raising to exponent $\pm1$. Hence $|G'(\zeta)|^{-1}\le\exp(O(\tau(b)\log b))=\exp(O(g))$. The last estimate follows from $\tau(b)\ll b^{1/4}$ and $\varphi(b)\gg b^{1/2}$, both immediate here by multiplying primewise estimates for squarefree $b$.

The remainder of $X^i f$ modulo $G^s$ is obtained by taking at each $\zeta$ the principal part of $X^i f/G^s$, summing these parts and multiplying by $G^s$. This polynomial has degree below $sg$ and the required local Taylor expansions. By Cauchy's estimate on the disk, the principal-part coefficients are bounded by
$$
 2^r\exp(O(sg))\rho^{-s}=\exp(O(r+s\log q)).
$$
Multiplication of each term by $G^s$ costs at most $2^{sg}$ in coefficient size by factoring into unit-modulus roots. Thus all cleared matrix entries have the claimed logarithmic bound. Pigeonholing as in [the small-coefficient argument](balanced-pade.md) proves the claim since $2r+2-sg\ge\eta r$.

### Evaluation

For the more general condition, group all primes $l\mid M_0$ according to their sign. Each contributes its full prime power to one side by the conjugate argument above. Choose $\sigma$ on the side with the larger product. At each place above a matching $l$, monic division and the binomial tail give $|A(z)-\sigma y B(z)|_v\le |G(z)|_v^s$. Their logarithmic contributions sum to at most $-2s v_l(M)\log l$. At the other finite places $Y$ is integral and $\alpha,\beta$ have coprime ideals, so the total is at most $(r+k+d/2)t\log Q$. At the complex place $|F(z)|\le2^d$ and the contribution is $O_\eta(r+s\log q)$. Summing over matching primes and using (3) or its generalization gives, if the expression is nonzero,
$$
 0\le t\log Q\big(r+k+d/2-sg(1/2+\epsilon)\big)
       +O_\eta(r+s\log q).
$$
Take $\eta$ small and $r$ a sufficiently large fixed multiple of $qg$ depending on $\epsilon$. The bracket is at most $-c_\epsilon r$ including rounding. Thus the expression must vanish when $C_1$ is large enough.

But $\chi q A^2-X^{2k}FB^2$ is a nonzero integer polynomial by the simple roots of $F$. Its logarithmic coefficient size is $O_\epsilon(q(g+\log q))$, while vanishing at $z$ requires leading coefficient divisible by $Q^t$ by §2. This contradiction proves the test.

## Checks

Run `python3 -B audit_complex_pade.py` with the Python standard library. The [check](audit_complex_pade.py) tests the mixed-index congruences in 14,256 cases across 72 complex sequences, including 405 returns and 7,037 negative factors. The one old prime times a signed square is $C_{30}=-5$ at $P=1,Q=2$. These finite checks do not verify the asymptotic results.

The same script checks the root value, sign exponent and binomial lift modulo $G^3$ for 62 pairs $(b,q)$ including 34 with the negative sign.

Independent review is pending. The proof is on paper, with no claim of priority or formal verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
