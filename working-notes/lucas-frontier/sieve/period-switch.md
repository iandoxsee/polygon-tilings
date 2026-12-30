# A return forces a change of period

**Proof draft for independent review.** Take coprime nonzero integers $P,Q$ with $P^2<4Q$ and nontorsion ratio of the roots of $X^2-PX+Q$. In $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$ a witness first divides the sequence at the specified index, avoids the discriminant, and has odd valuation there.

Suppose an odd prime $q$ outside $Q(P^2-4Q)$ first divides at $H=2^c h$ with $h$ odd, $h\ge5$. Write $a=\operatorname{rad}(h)$. Let $\mathcal S_m$ be the binary space of signatures of the real sine units at $m=q^j$, as in [the window test](windows.md#1-what-a-missing-witness-would-imply). Write $\delta$ for its codimension at $q$, and $D_j$ for the increase of codimension from $q^{j-1}$ to $q^j$.

* If $\delta=0$, **every $Hq^b$, $b\ge1$, has a witness**. There is no angle, height, prime count, relative size or asymptotic condition. The same conclusion holds if $\delta>0$ and $q>8daKT$ with $K=\delta+1,\ T=K(K+1)/2$, and here $d=1$ for even $PQ$, $d=6$ otherwise.
* Independently, at $Hq^b$ it suffices that **one** layer $2\le j\le b$ have

$$ D_j\le \lceil q/r_0\rceil-a,\qquad
 r_0=\begin{cases}3&Q\text{ even},\\5&Q\text{ odd}.\end{cases} $$

If $Q\equiv2\bmod4$ and $2^{\max(c-1,0)}h/a=1$, require $j<b$ in this second test. In particular zero new deficiency always suffices at an eligible layer.

A [third test](#4-three-positions-can-replace-full-rank) needs only one short odd set in the signature space. We have no theorem that these sign conditions cover all primes. The [high-layer bound](towerupper.md) gives one way to ensure the second test eventually at each $q$. Neither test addresses indices without a returning prime.

**Idea.** Full signatures force a projected binary word to be one everywhere. Its entries come from translates of the coprimality filter, so one whole period has even weight. What if the word changes formula before a whole period fits? The first index only gives $q\ge2a-1$. But the square class of a hypothetical failure forces $q\ge4a-1$ for even $Q$ and $q\ge8a-1$ for odd $Q$. The extra room in the odd case pays for the extra reference interval at two.

![One of the three pieces must contain a full period of the filter.](period-switch.svg)

**Example.** At $(P,Q)=(7,23)$ the roots have nontorsion ratio since its rational trace is nonintegral. We have $U_5=-451=-11\cdot41$, and $41$ divides no earlier positive term or the discriminant $-43$. The [binary elimination](audit_period_switch.py) gives $\dim\mathcal S_{41}=20$ out of 20. Thus the result applies to **every** $5\cdot41^b$, starting at 205. Here the old sufficient condition $q>12a$ would require $41>60$. The picture uses the actual cutoffs at 205, whose numerical values are incidental to the proof.

**A larger example without an angle test.** The [earlier comparison](two-multipliers.md) handled $P=1$, $H=13$, $q=46489$ in six classes of $Q$. Here the sign rank at $46489$ is $23244$ out of $23244$. The audit checks that the polynomial of signs for a primitive root is coprime to $X^{23244}-1$ over the binary field, so its cyclic shifts span everything. Thus **any** admissible coefficients with that first index work. For example $P=7,Q=465$ give $U_{13}=-5342661326926559$. Every even multiplier congruent to one modulo 13 has magnitude at least 12, and $12\arcsin(7/(2\sqrt{465}))/\pi>1/6$ already by $\arcsin x\ge x$. Even the best choice of such multipliers misses this example. The [real-root theorem](return-rank.md) separately handles positive discriminants.

## 1. The extra room

Write $n=Hq^b$, $C_n=\Phi_n(\alpha,\beta)$ for the homogeneous cyclotomic factor of the characteristic roots. The reduced root ratio at $q$ has order $H$, so $H\mid q\pm1$ and $q\ge2h-1$, in particular $q\ge11$. Assume failure. By the [old valuation calculation](return-rank.md#1-locate-the-old-factor) $v_q(C_n)=1$ and every other odd prime has even valuation. If $2\Vert Q$, $c\le1$, $h=a$, $b=1$, the [squarefree theorem](squarefree-complete.md) already contradicts failure since $n>30$.

We record why $C_n\equiv1$ modulo four for even $Q$ and modulo eight for odd $Q$. This uses the [neighbor argument](neighbor-compression.md#2-why-the-criterion-works-for-arbitrary-coefficients), with only four needed in the even case.

* For even $Q$, the roots lift separately at two and the even one has valuation $v_2(Q)$. In $\Phi_{\operatorname{rad}(n)}$ evaluated on the roots raised to $n/\operatorname{rad}(n)$ the even argument vanishes modulo four by the preceding exception. The remaining odd argument has even exponent.
* For odd $Q$ let $x=P^2/Q-2$ and define $R_n$ by $\Phi_n(X)=X^{\varphi(n)/2}R_n(X+X^{-1})$. Then $C_n=Q^{\varphi(n)/2}R_n(x)$ with even exponent. For even $P$, $x\equiv\pm2\bmod8$ and $R_n(\pm2)=1$ since $n$ has two distinct odd prime divisors.
* For odd $P,Q$, put $L_i(z+z^{-1})=z^i+z^{-i}$ and $y=L_{q^{b-1}}(x)$. This is odd since a root of trace one in characteristic two has order three. Thus $R_H(y)$ is odd since the roots of $\Phi_H$ modulo two have order $h\ge5$. Now $R_n(x)=R_H(L_q(y))/R_H(y)$ by cyclotomic substitution. At $e=\pm1$ congruent to $y$ modulo four, $L_q(e)=e$ and $L_q'(e)=\pm q$ by evaluation and differentiation at primitive third or sixth roots. Hence $L_q(y)\equiv y\bmod8$.

Consequently $C_n=q^*z^2$, $q^*=(-1)^{(q-1)/2}q$. At every odd prime $r\mid -\Delta=4Q-P^2$, equality of roots gives a nonzero square modulo $r$ since $\Phi_n(1)=1$. Thus $(r/q)=(q^*/r)=1$. If $2\mid\Delta$ then $Q$ is odd so $q^*\equiv1\bmod8$ gives $(2/q)=1$ too. As $-\Delta>0$, we have $(\Delta/q)=(-1/q)=:\epsilon$. Frobenius sends the ratio to itself or its inverse accordingly, so $H\mid q-\epsilon$. Since also $4\mid q-\epsilon$, strengthened to $8\mid q-\epsilon$ for odd $Q$, the claimed room follows, even with $h$ in place of $a$.

## 2. The projected word

Choose the retained conductor $D=hm$, $m=q^j$, with $t=2^{\max(c-1,0)}q^{b-j}$. Initially require $4\mid Q^t$ for even $Q$. By [normalization](power-centers.md#1-one-normalization-for-all-coefficients) the resulting element has precisely one odd valuation, above $q$, and is one modulo four. Up to a constant its real signs are a prefix through $k=\lfloor D\rho\rfloor$, with folded angle $\rho$ as defined there, plus a reference prefix through $l=0,\lfloor D/6\rfloor$ or $\lfloor D/3\rfloor$. For even $Q$ take $l=0$. For $0<y<m$ write

$$ B_k(y)=\sum_{|i|\le k,\ i\equiv y\bmod m}u(i)\pmod2,
 \qquad u(i)=[(i,a)=1],\qquad Y=B_k+B_l. $$

On the units modulo sign, $Y+\mathbf1\in \mathcal S_m^\perp$. Indeed by Hilbert reciprocity testing against a sine unit of conductor $m$ gives the Legendre bit of its odd multiplier at $q$ since the root of unity reduces to one. The real signs project by summing over the fibers, giving $Y$ since the fiber size $\varphi(h)$ is even. The all-ones vector gives that same Legendre bit by the permutation sign on the cyclic unit group. These are the [window equations](windows.md#1-what-a-missing-witness-would-imply). In particular $Y$ cannot be zero since there is a nonsquare multiplier.

When $2\Vert Q$ and $t=1$, the hypotheses and §1 leave only nonsquarefree $h$. Use $5-2(\zeta_D+\zeta_D^{-1})$ as totally positive reference matching the element $Z_0$ of the normalization modulo four. Its relative norm to conductor $m$ is one modulo four by the vanishing trace on removing a repeated prime of $h$, as in [the repeated-prime comparison](angle-lock.md). Norm compatibility therefore gives the same projection with $l=0$.

## 3. One complete period

At $j=1$, full rank gives $Y=\mathbf1$. For the small positive deficiency bound the same equality follows from [the compressed two-endpoint argument](angle-lock.md#2-why-a-small-deficiency-forces-exact-agreement) applied to $Y+\mathbf1$. Its only inputs are the two filtered intervals, the second endpoint a multiple of $q/6$ before flooring, and orthogonality. The filter has period $a$ here. When $PQ$ is even the reference is absent (for even $P$, $V_t=\alpha^t+\beta^t$ is even and $V_t^2/Q^t-2\equiv2\bmod4$). Thus the multiplier in that argument can be taken to be the approximating integer itself, without the factor six. In detail pick $1\le i\le4K$ so $diD\rho$ lies within $q/(4K)$ of a multiple of $q$. Then $di$ aligns the reference exactly and the cleared Laurent width is at most $4daKT+q/2<q$, as required.

For $0<y<m$ the summation in $B_k$ takes the form

$$ \sum_{v:\ -k\le y+vm\le k} u(y+vm). $$

The list of $v$ changes at most twice, at most once on $1\le y\le(m-1)/2$ since the two changes are reflections. More precisely for $k=Lm+r$ the upper bound is $L-1+[y\le r]$, the lower bound $-L-[y\ge m-r]$. Thus at $m=q$ the half interval has at most two pieces for even $Q$ and three for odd $Q$. By §1 its length is respectively at least $2a-1$ and $4a-1$. Some piece contains $a$ consecutive positions. Every translate of $u$ sums to $\varphi(a)$ there, even since $a\ge3$. But the constant one sums to one. This proves the first test.

For $j\ge2$ choose a nonzero fiber of $Y$ under reduction to $M=m/q$. Take its representatives $y+iM$ for one unit $0<y<M$ and $0\le i<q$. Across this whole list there are at most $r_0$ pieces. On the longest, of length at least $L=\lceil q/r_0\rceil$, the entries repeat with period $a$ and each complete period sums to zero since $(M,a)=1$. By §1, $L\ge a$. The fiber cannot be constant one.

Choose a generator $\tau$ of the reduction kernel acting on this fiber by one step, possible since $m\mid M^2$. Then $(1+\tau^a)Y$ is nonzero since $q\nmid a$, yet has at least $L-a$ consecutive zeros on the fiber. Its translates by $\tau$ span at least $L-a+1$ dimensions by the triangular matrix ending at the next one. All lie in the orthogonal complement of the signatures and sum to zero along every fiber. This space has dimension $D_j$ by [the norm and projection argument](windows.md#4-what-would-have-to-go-wrong-at-every-higher-power), proving the second test.

## 4. Three positions can replace full rank

Only a short odd set is needed. Take $I\subseteq\{1,\ldots,(q-1)/2\}$ of odd size, no element divisible by $a$, whose **indicator** belongs to $\mathcal S_q$. Set $r=1$ for even $PQ$ and $r=2$ otherwise. In the setting of the first test, all exponents are covered whenever

$$ (q-1)/2>(a-1)\left(1+r\sum_{i\in I}i\right). $$

This extends the [short-window criterion](windows.md#3-two-short-intervals-at-the-prime) to both references and mixed even and odd multipliers. The sum of the multipliers controls the number of pieces.

Indeed for each $1\le y\le(q-1)/2$, translating the indicator and pairing with $Y+\mathbf1$ gives $\sum_{i\in I} Y(iy)=1$. Keep $iy$ **unreduced** in the formula for $B_k$. As $y$ runs over this half interval the range of allowed $v$ in $|iy+vq|\le k$ changes at most $i$ times. To see it, move $iy$ continuously from just above zero to just below $iq/2$. For $k$ not divisible by $q$, the two boundary classes $\pm k\bmod q$ give one crossing in each open half-block of length $q/2$. A boundary at an integer sample changes membership on just one side of that sample. For $q\mid k$ a simultaneous exit and entry occurs at a multiple of $q$, never a sampled point. Thus the claimed bound still holds. A reference costs at most another $i$ changes.

Some piece contains $a$ consecutive positions. Each summand $u(iy+vq)$ has even sum there. In fact with $g=(i,a)<a$ the count is zero or $g\varphi(a/g)$ by the Chinese remainder theorem. This contradicts the odd weight of the constant one.

| $q$ | Missing dimensions | $I$ | Example $h$ | Left side | Right side for odd $PQ$ |
|---:|---:|---|---:|---:|---:|
| 2689 | 2 | 1, 3, 5 | 21 | 1344 | 380 |
| 7681 | 4 | 1, 3, 6 | 15 | 3840 | 294 |
| 9601 | 2 | 1, 2, 3 | 75 | 4800 | 182 |
| 14281 | 3 | 1, 2, 6 | 357 | 7140 | 6764 |

For each row read $H=h$ for example. Either coefficient parity works. Such ranks are realizable by taking $P=1$ and any integer $Q>1$ congruent to $z/(1+z)^2$ modulo $q$ for $z$ of order $H$ in the prime field. Indeed the two roots modulo $q$ are $z/(1+z),1/(1+z)$, and over the complex numbers the ratio has nonintegral rational trace. The [audit](audit_period_switch.py) checks membership by reducing the three monomials modulo the gcd of the sign polynomial and $X^{(q-1)/2}-1$. Their sum must vanish. These tests give no guarantee that a sufficiently short set exists for every $q$.

![Three nonzero binary remainders add to zero at a prime with missing signatures.](short-signatures.svg)

[Lean](PeriodSwitch.lean) verifies the lengths and parity obstruction of §3 at the first layer. [Axioms](period-switch-lean.txt) and [finite checks](audit_period_switch.py) are separate from the reciprocity proof. The arithmetic and assembly remain paper arguments. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with this research.

## What Lean now covers

[FullReturn.lean](FullReturn.lean) builds on the parity proof and verifies the cutoff decomposition, signature span argument and the quadratic reciprocity step giving room. With two nontrivial cutoffs the formal parity argument needs only $q\ge6a-3$. With a single cutoff $4a-1$ suffices. These are lengths for the combinatorial step. The arithmetic bound of §1 is unchanged.

![Three inputs and the formal argument](full-return.svg)

The Lean theorem **all_powers** assumes the Frobenius order divisibility, full signature rank and **FailureData**. The last hypothesis includes the signed square class, congruences, local square conditions and orthogonality to each sine signature. In particular this file does not derive the Hilbert reciprocity comparison. [Axiom report](full-return-lean.txt) and verification command follow.

~~~sh
bash verify_full_return.sh | diff - full-return-lean.txt
~~~

See [short jumps](short-jump.md) for even certificates and [splitting the period](split-period.md) for the bound uniform in $H$ at bounded deficiency. Those arguments are outside Lean.
