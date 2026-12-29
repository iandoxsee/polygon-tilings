# A returning prime can force a sign imbalance

**Proof draft for review.** Fix nonzero coprime integers $P,Q$ with $\Delta=P^2-4Q<0$. Suppose the roots $\alpha,\beta$ of $X^2-PX+Q$ have nontorsion ratio. Define $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime outside $\Delta$ first dividing $U$ there with odd valuation.

Write $m=\operatorname{rad}(n)$ and $t=n/m$. Suppose at least two odd primes divide $n$ and write $q$ for the largest prime of $n$. There is a constant $C=C(P,Q)$ such that for all sufficiently large $q$, if
$$
 t\ge C\varphi(m)
$$
then there is a witness unless **all** of the following conditions hold.

* $q\equiv-1\pmod{24}$ and $(\Delta/q)=-1$.
* $q$ first divides $U$ at $H=n/q^{v_q(n)}\mid(q+1)/2$, with $v_q(n)\ge2$.
* Every prime dividing $35P Q\Delta$ is a square modulo $q$.
* $C_n=\Phi_n(\alpha,\beta)=-qY^2$ for an integer $Y$ prime to $q$.

For cube-full $n$ (every prime exponent at least three), the size condition is automatic for large $n$ since $m^3\le n$. No assumption about the order of two is used.

**Idea.** Small congruences leave two possible classes, $q\equiv\pm1\pmod{24}$. For the positive class, use the cyclic quartic field at $q$. A single returning factor forces a square root of a ratio to have norm $-1$. Along the four conjugates this means an odd number of sign reversals. The four signs cannot balance, even when every prime of $Q$ splits completely. This replaces the splitting hypothesis in the [previous sign argument](aligned.md) for these returns.

![The four signs at a coefficient prime cannot have zero sum.](quartic-return.svg)

## 1. Only two possible residue classes

Suppose a witness is absent. By [the complex-root estimate and return calculation](complex-pade.md#3-how-to-force-the-sign), taking $C$ sufficiently large,
$$
 C_n=\Phi_n(\alpha,\beta)=\chi q Y^2,\qquad
 q\nmid Y,\quad \chi=(\Delta/q),\quad H=n/q^{v_q(n)}\mid q-\chi.
$$
Here $q$ first divides $U$ at $H$ and $a=v_q(n)\ge2$. As $q$ grows, $H$ tends to infinity because each fixed $U_H$ is nonzero.

**Modulo eight.** Put $k=m/q=\operatorname{rad}(H)>2$. We claim $C_n\equiv1\pmod8$. For even $Q$ reduce $C_n=\Phi_m(\alpha^t,\beta^t)$ at two. One root is an odd unit in $\mathbb Q_2$ and the other vanishes modulo two. Since $t$ is large and $\varphi(m)$ even, this proves the claim.

For arbitrary $Q$, define integral trace polynomials
$$
 A_j(X+X^{-1})=X^{-\varphi(j)/2}\Phi_j(X)\quad(j>2),\qquad
 L_i(X+X^{-1})=X^i+X^{-i}.
$$
Set $x=P^2/Q-2$ and $y=L_t(x)$. Reciprocity and the cyclotomic quotient give
$$
 C_n=Q^{t\varphi(m)/2} A_m(y),\qquad
 A_m(T)A_k(T)=A_k(L_q(T)).
$$
Now suppose $Q$ is odd. The power of $Q$ is 1 modulo eight since two odd primes divide $m$. For $b=\pm2,\pm1$, $L_q(b)=b$ because $q\equiv\pm1\bmod6$, so $A_m(b)=1$ whenever $A_k(b)\ne0$.

* If $P$ is even then $x\equiv\pm2\pmod8$, hence $y\equiv\pm2\pmod8$ by the trace recurrence. For odd $P$ and $3\mid t$, the same holds since $L_3(x)=x^3-3x\equiv\pm2\pmod8$ for odd $x$. At either endpoint $A_k$ is nonzero since $k>2$.
* For odd $P$, $3\nmid t$ and even $t$, $L_2(x)\equiv-1\pmod8$ and thus $y\equiv-1\pmod8$. Here $k\ne3$ because $H$ would then equal 3. Hence $A_k(-1)\ne0$.
* For odd $P$ and $\gcd(t,6)=1$, $H>6$ forces a prime $r>3$ in $k$. Choose $b=\pm1$ with $x\equiv b\pmod4$ so $y\equiv b\pmod4$. Then $A_k(b)$ is odd. Indeed a zero modulo two would require a primitive third root to have order $k/\gcd(k,2)$ by cyclotomic reduction, impossible. Differentiate the polynomial identity above at $b$ to obtain $A'_m(b) A_k(b)=A'_k(b)(L'_q(b)-1)$. At $b=v+v^{-1}$ with $v$ of order three or six, $L'_q(b)=q(v^q-v^{-q})/(v-v^{-1})=\pm q$. Hence $A'_m(b)$ is even. Taylor expansion gives $A_m(y)\equiv A_m(b)=1\pmod8$.

Thus $Y$ is odd and $q\equiv\chi\pmod8$.

**Modulo three.** We also have $q\equiv\chi\pmod3$. Otherwise $3\nmid k$ since $H\mid q-\chi$. Reduce the roots in $\mathbb F_9$. Then
$$
 C_n=\frac{\Phi_k(\alpha^{tq},\beta^{tq})}{\Phi_k(\alpha^t,\beta^t)}
 \equiv1\pmod3.
$$
Indeed, with two nonzero roots the denominator cannot vanish since $k$ has an odd prime factor and $\mathbb F_9^\times$ has order eight. Raising to $q$ acts as the identity or inversion. Inversion gives the factor $Q^{-t\varphi(k)}=1$ by symmetry and even degree. If one root vanishes, the other is a unit of $\mathbb F_3$, giving the same answer. But $\chi qY^2$ cannot be 1 modulo three when $\chi q\equiv-1\pmod3$.

### Further necessary conditions in the negative class

Suppose $q\equiv-1\bmod24$, so $C_n=-qY^2$. Then $H\mid(q+1)/2$ and every prime dividing $P Q\Delta$ is a square modulo $q$. The same is true of $5$ and $7$.

For odd $\ell\ne q$, a nonzero square reduction of $C_n$ gives $(\ell/q)=(-q/\ell)=1$ by reciprocity. For $\ell\mid Q$ use $P^{\varphi(n)}$, and for $\ell\mid P\Delta$ use $Q^{\varphi(n)/2}$ since the powered roots are equal or opposite and $A_m(\pm2)=1$. Two is already a square. In particular $Q$ is a square at $q$. As $\alpha^{q+1}=Q$ in the residue field, the ratio $\alpha/\beta=\alpha^2/Q$ has order dividing $(q+1)/2$. This extends the [earlier residue observation](two-routes.md) to the present hypotheses.

For $\ell=5,7$ with $\ell\nmid Q$, if $\ell\mid H$ then $-q\equiv1\pmod\ell$. Otherwise the order of the reduced root ratio divides $\ell-1$ or $\ell+1$, hence divides 24. Its $t$th power cannot have order $k$ once $H>8$. Indeed the order of the ratio itself would then be divisible by $H$, since $t=(H/k)q^{a-1}$. Consequently $A_k(y)\ne0$ modulo $\ell$, while $L_q(y)=y$ by inversion. Thus $A_m(y)=1$ again, proving the assertion.

It remains to exclude $q\equiv1\pmod{24}$. From now on $\chi=1$ and $H\mid q-1$.

## 2. Four pieces

Use the [quartic specialization of the cyclic-field construction, §§1–2](aligned.md), with its moving prime denoted here by $q$. Put $k=m/q$, $d_0=\varphi(m)/4$, $z=(\beta/\alpha)^t$. Let $u$ generate $\mathbb F_q^\times$, $J$ be the fourth powers, $I_j=u^jJ$ for $j\bmod4$ and $L=\mathbb Q(\zeta_q)^J$. Write $\sigma$ for the automorphism induced by $u$. As $-1\in J$, $L$ is real. Set
$$
 F_j(X)=\prod_{h\in I_j}\prod_{\xi\text{ primitive of order } k}(1-\zeta_q^h\xi X),
 \qquad D_j=\alpha^{td_0}F_j(z).
$$
The integral $D_j\in L$ satisfy $D_j=\sigma^j D_0$ and $N_{L/\mathbb Q}D_0=C_n$. Every finite valuation of $D_1/D_0$ is even by disjointness off $q$ and total ramification at $q$. At the unique prime $\mathfrak q$ over $q$ each $D_j$ has valuation exactly one. These facts and odd narrow class number use no splitting condition at primes of $Q$.

We will show that there is $\theta\in L$ with
$$
 \theta^2=D_1/D_0. \tag{1}
$$
This follows if $PQ$ is even or $3\mid t$ by [§2 there](aligned.md#2-the-square-classes-of-the-pieces). We defer the other cases to §4.

## 3. A forced norm and its local signs

A uniformizer of $L$ at $\mathfrak q$ is $\pi=\prod_{h\in J}(1-\zeta_q^h)$, whose absolute norm is $q$. Modulo $\mathfrak q$,
$$
 D_1/D_0\equiv\sigma\pi/\pi\equiv u^{(q-1)/4}.
$$
Indeed $D_0/\pi$ is a unit, inertia fixes its residue, and in the full cyclotomic field each quotient $(1-\zeta_q^{uh})/(1-\zeta_q^h)$ reduces to $u$. Thus $\theta^2$ reduces to a primitive fourth root by (1). Consequently
$$
 N_{L/\mathbb Q}\theta=-1, \tag{2}
$$
since its square is 1 and it reduces to $\theta^4\equiv-1$.

Take $K=L\mathbb Q(\alpha)$ and extend $\sigma$ fixing $\alpha$ (the quadratic field is imaginary). For $\ell\mid Q$ there is one place of $\mathbb Q(\alpha)$ where $\beta$ is small, with completion $\mathbb Q_\ell$. At any $v$ above this place the series $f_j=\sqrt{F_j}$ with constant term one converge at $z$ for large $t$, by integrality of $4^i[X^i]f_j$. Put
$$
 s(v)=\theta f_0(z)/f_1(z)\in\{1,-1\}.
$$
Apply $\sigma^j$ to the equality at $\sigma^{-j}v$ and multiply for $0\le j<4$. The series telescope, giving $\prod_j s(\sigma^{-j}v)=-1$. An orbit of length one or two would give $+1$. Hence $\ell$ splits completely in $L$ and the sum of these four signs is $\pm2$.

Each group of four places contributes four signs of sum $\pm2$ with equal individual weight $t v_\ell(Q)\log_2(\ell)/8$ in the absolute height normalization. The total small weight is $tW$ with $W=(\log_2 Q)/2>0$. The signed weight has absolute value at least
$$
 \frac{t}{4}\min_{\pm}\left|\sum_{\ell\mid Q}\pm v_\ell(Q)\log_2\ell\right|>0
$$
by unique factorization. Choose the sign of $\theta$ so $Y'=\theta F_0(z)$ matches $f_0(z) f_1(z)$ on at least $(1/2+\delta)tW$ of the weight for some fixed $\delta>0$. Since $(Y')^2=F_0(z)F_1(z)$, [the determinant estimate, §4](aligned.md#4-applying-the-determinant-estimate-over-a-number-field) gives
$$
 tW/(2d_0)\le1/(2\delta^2)+o(1).
$$
It applies to any two distinct cosets, uniformly in $k$, without the splitting hypothesis of that note. This contradicts $t\ge C\varphi(m)$ for large enough $C$.

## 4. The dyadic correction

Assume $P,Q$ odd and $3\nmid t$. Choose $w_0$ of order three for $Q\equiv1\pmod4$ and order six for $Q\equiv3\pmod4$, and put $w=w_0^t$. Then $z+z^{-1}\equiv w+w^{-1}\pmod4$ at dyadic places by the trace recurrence. As in [the trace calculation, §7](aligned.md#7-odd-coefficients-and-complex-roots), write
$$
 T_I(X)=X^{-(q-1)/8}\prod_{h\in I}(1-\zeta_q^h X),\qquad
 R_j=w^{-d_0/2}F_j(w)=\prod_{e\mid k}T_{eI_j}(w^e)^{\mu(k/e)}.
$$
Thus $D_j\equiv Q^{td_0/2}R_j\pmod4$. All $T_I(v)$ here are in $L$ by inversion symmetry, and are dyadic units. Their norms are $q$ at $v=1$ and 1 otherwise, by evaluating $v^{-(q-1)/2}\Phi_q(v)$ with $q\equiv1\pmod{24}$.

Choose a prime $r>3$ dividing $k$ if possible. Otherwise $H=2^j3$ since $3\nmid t$ and $H$ has an odd prime factor. As $H$ grows, $t$ is then even, so $w$ has order three and we may take $r=2$. In either case $w^{er}=w^{\pm e}$ whenever $e\mid k/r$. Now $r$ is a square modulo $q$ by quadratic reciprocity, including the supplement for two.

Work in the additive square-class group of $L$. Let $\sigma_r$ denote the automorphism induced by $r$. Pairing the divisors $e,er$ gives
$$
 [R_1/R_0]=\sum_{e\mid k/r}(1+\sigma)(1+\sigma_r)[T_{eI_0}(w^e)] .
$$
If $r$ is a fourth power, the operator vanishes. Otherwise $\sigma_r=\sigma^2$ and the operator equals $1+\sigma+\sigma^2+\sigma^3$, the norm. Since $\sqrt q\in L$ by the quadratic subfield formula, the norm values above show $[R_1/R_0]=0$. The element $D_1/D_0$ is consequently a unit square modulo four at each dyadic place. With even valuations elsewhere, adjoining its square root gives an extension unramified at all finite places. Odd narrow class number proves (1).

**Limit.** This mechanism uses a real quartic field with only one ramified prime. A two-sign analogue with product $-1$ would give a vanishing sum. The class $q\equiv-1\pmod{24}$ remains open here.

**Checks.** Run `python3 -B audit_quartic_return.py`. The script checks 1,524 normalized trace values modulo eight, 898 dyadic norms, 544 ratio signs and 207 fixed points over $\mathbb F_9$. These finite checks do not verify the asymptotic estimate or the class field argument. The proof is a draft, without a claim of priority or Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted in the argument and checks.
