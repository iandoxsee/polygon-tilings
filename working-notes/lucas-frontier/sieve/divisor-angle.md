# A returning prime and the gaps between divisors

**Proof draft.** Let $P,Q$ be nonzero coprime integers with $\Delta=P^2-4Q<0$. Replace $P$ by $|P|$ throughout, which preserves divisibility. Write $\alpha,\beta=\sqrt Q\exp(\pm i\theta)$ with $0<\theta<\pi/2$ and suppose their ratio has infinite order. Use $U_j=(\alpha^j-\beta^j)/(\alpha-\beta)$ and $V_j=\alpha^j+\beta^j$.

Suppose an odd prime $q\equiv3\pmod4$, $q\nmid Q\Delta$, first divides $U$ at $H>2$. Put $n=Hq^b$ for **any** $b\ge1$. A witness is a prime outside $\Delta$ first dividing $U$ at $n$ to odd order.

Write $C=\Phi_n(\alpha,\beta)$ for the homogeneous cyclotomic value. Assume $C\equiv1\bmod8$, or just $C\equiv1\bmod4$ if $q\equiv7\bmod8$. For example, the hypothesis holds in each of these cases.

* $P$ even, with no further restriction.
* $8\mid Q$, or more generally $8\mid Q^{n/\operatorname{rad}(n)}$.
* $P,Q$ odd and $9\mid n$.
* $q\equiv7\bmod8$ and either $4\mid Q$, or $P,Q$ odd with the odd part of $H$ different from three.

**Claim.** If there is no witness then $q\equiv7\pmod8$ and $R=(q+1)/(2H)$ is a positive integer. Take any $B\mid R$ whose consecutive positive divisors have ratio at most four. This includes $B=1$. Write
$$
 H\theta=a\pi+\delta,\qquad |\delta|<\pi/2.
$$
Then
$$
 0<|\delta|<\frac{\pi}{2B}. \tag{1}
$$
Moreover, if $p\mid H$ is prime and some $r\mid 2B$ satisfies $r\equiv-1\pmod p$, then $p\nmid a$. In particular $3\mid H$ forces $3\nmid a$, and $2\mid H$ forces $a$ odd.

The gap condition here concerns the divisors of $B$. One can grow $B$ from 1 by multiplying by prime factors $p$ of $R$ in increasing order while $p\le4B$. Indeed the divisors of the new product include the previous list and its $p$-fold dilation, which overlap or have gap ratio at most four. Adding any remaining divisors can only decrease gaps.

**Higher powers.** Section 4 gives an explicit bound $q^{b-1}|\delta|<\pi/(2R)$ when $B=R$ and enough divisors of the two neighbors of $q$ are available.

**Why this helps.** The sign of the companion term $V$ alone confines the angle to a half circle. A quotient of $U$ chooses the same quarter circle at every divisor. Multiplying by at most four then prevents the angle from going all the way around the circle between observations.

## 1. What the returning prime sees

Here $H\mid q\pm1$ by reduction, so $q$ is the largest prime of $n$ and $q\nmid P$. Since $H>2$ is coprime to $q$, we have $4\mid\varphi(n)$ and $\Phi_n(1)=\Phi_n(-1)=1$. Indeed $n$ has two odd prime factors or is divisible by four and an odd prime.

**Checking the initial congruence.** For even $P$, $X^{-\varphi(n)/2}\Phi_n(X)$ is an integral polynomial in $X+X^{-1}$ by reciprocity. At $X=\alpha/\beta$ the argument is $P^2/Q-2\equiv\pm2\pmod8$. At the exact arguments $\pm2$ the value is one. Multiplying by $Q^{\varphi(n)/2}$ preserves the congruence. For odd coefficients and $9\mid n$ use this proof at $n/3$ with roots $\alpha^3,\beta^3$, since $V_3=P^3-3PQ$ is even and $\Phi_n(X)=\Phi_{n/3}(X^3)$. The index $n/3$ still has two odd prime factors or a factor four and an odd prime.

For even $Q$ take the roots in the 2-adics by their distinct residues. Set $t=n/\operatorname{rad}(n)$. In the homogeneous factor with index $\operatorname{rad}(n)$ and roots raised to $t$, the even root to this power vanishes modulo eight if $8\mid Q^t$, or modulo four if $4\mid Q$. This leaves the odd root raised to $\varphi(n)$, giving one in the corresponding modulus.

Finally take $q\equiv7\bmod8$ and $P,Q$ odd. The ratio $\gamma=\alpha/\beta$ has order three in the residue field at two, so $\gamma^6\equiv1\bmod4$ in the unramified root ring. Set $x=\gamma^{q^{b-1}}$. If the odd part of $H$ differs from three then $\Phi_H(x)$ is a unit by cyclotomic reduction at two. We have $x^q\equiv x^{\pm1}\bmod4$ since $q>3$. Thus the quotient $\Phi_H(x^q)/\Phi_H(x)$ is $1$ or $x^{-\varphi(H)}$ modulo four. Multiplication by $\beta^{\varphi(n)}$ gives $Q^{\varphi(n)/2}\equiv1\bmod4$ in both cases, using even $\varphi(H)$.

The [return valuation argument](return-rank.md#1-locate-the-old-factor) uses only the order and unramifiedness at the odd prime in this step. Explicitly, at $q$ raising the ratio $\gamma=\alpha/\beta$ from exponent $Hq^{b-1}$ to $Hq^b$ increases the valuation of its difference from one by one in an unramified extension. Only the factor $C$ in this quotient has order $H$ after removing powers of $q$. Hence $v_q(C)=1$. At any odd $\ell\mid C$, the reduced order is $n/\ell^{v_\ell(n)}$, so no smaller index prime can occur since $q$ divides neither neighbor of that prime. Two is excluded by the initial congruence. Every other divisor prime is primitive with unchanged valuation. Consequently failure requires $C=-qY^2$ and $q\equiv7\bmod8$. Indeed modulo four the sign must be negative, and if $q\equiv3\bmod8$ the stronger congruence required above is impossible.

Every prime divisor of $PQ\Delta$ is a square modulo $q$. For two this follows from $q\equiv7\bmod8$. For odd $\ell$ the value $C$ reduces to a nonzero square, giving $(\ell/q)=(-q/\ell)=1$. Indeed use $P^{\varphi(n)}$ at primes of $Q$ and the trace polynomial evaluated at $\pm2$ at all others. Thus $(Q/q)=1$ and $(\Delta/q)=-1$, so $\alpha^{q+1}=Q$ after reduction. Then $\gamma^{(q+1)/2}=1$ since $\gamma=\alpha^2/Q$. This gives the integer $R$.

We need a slightly wider test. For any odd prime $\ell\nmid qQ$ where the reduced order divides $q+1$ but differs from $H$, again $(\ell/q)=1$. For $\ell\mid H$ use $-q\equiv1\bmod\ell$ directly. Otherwise in the residue field
$$
 C=\beta^{\varphi(n)}
 \frac{\Phi_H(\gamma^{q^b})}{\Phi_H(\gamma^{q^{b-1}})}
 = Q^{\varphi(n)/2}.
$$
Indeed the two arguments are inverse and the denominator is nonzero. By reciprocity the ratio equals $(\gamma^{q^{b-1}})^{-\varphi(H)}$, which equals $\gamma^{\varphi(n)/2}$ because $q+1$ annihilates the order and $\varphi(H)$ is even. This proves the test by quadratic reciprocity. It is a version of the [earlier residue test](two-routes.md#1-which-primes-can-return).

## 2. Both signs at every divisor

Put $W=\alpha^H=\beta^H$ in the residue field at $q$. Frobenius fixes this common value. For every $r\mid R$ all prime factors of the absolute values of
$$
 V_{rH},\qquad T_r=U_{rH}/U_H
$$
are squares modulo $q$. To see this, at $q$ the values reduce respectively to $2W^r$ and $rW^{r-1}$, both nonzero, using the length-$r$ geometric sum for $T_r$. No coefficient prime of $Q$ occurs. At odd primes of $V_{rH}$ the ratio has $rH$-th power $-1$, so the preceding test applies. At odd primes of $T_r$ the order divides $rH$. If the order equals $H$, the geometric sum forces the prime to divide $r$, so it divides $q+1$ and is again a square modulo $q$.

The symbol of each integer is therefore its sign. Every prime of $2R$ is itself a square modulo $q$, so with $\sigma=(W/q)$ we have
$$
 \operatorname{sgn} V_{rH}=\sigma^r,\qquad
 \operatorname{sgn} T_r=\sigma^{r-1}.
$$
At $r=1$ we get $\sigma=(-1)^a$. Substitution of the real angle gives $\cos(r\delta)>0$ and $\sin(r\delta)/\sin\delta>0$. Equivalently $r|\delta|$ lies in the first open quadrant modulo $2\pi$. Along the sorted divisors of $B$ it cannot wrap around, by induction since each successive ratio is at most four. This proves (1).

**One more step when $B=R$.** In this case the [neighboring-index test](four-complex.md) gives the narrower interval
$$
 \theta-\pi/2<R\delta<\theta.
$$
Indeed take $j=RH=(q+1)/2$ and $k=j-1$. The test of §1 works also for orders dividing $q-1$ and different from $H$, since the two arguments of the quotient are now equal and $\gamma^{\varphi(n)/2}=1$. Every prime factor of $V_k,U_k$ is therefore a square modulo $q$, since its order divides $2k=q-1$ whereas $H>2$ divides $q+1$. At $q$ the values are $PW^R/Q,-W^R/Q$, respectively. Their signs are $\sigma^R,-\sigma^R$. Hence $\cos(R\delta-\theta)>0$ and $\sin(R\delta-\theta)<0$. By (1) the angle lies strictly between $-\pi$ and $\pi/2$, proving the refinement.

## 3. The numerator of the nearby fraction

Suppose $p\mid H$, $r\mid 2B$ and $r+1=cp$. Put $d=H/p$. All primes of $U_{rd}$ and $U_d$ are squares modulo $q$ by §1 since $rd\mid q+1$ and $H\nmid rd$. But at $q$ we have
$$
 U_{rd}/U_d\equiv-W^c Q^{-d},
$$
by $rd=cH-d$. Hence the sign of the quotient is $-\sigma^c$. If $p\mid a$, then $d\theta=(a/p)\pi+\delta/p$ and $r|\delta|<\pi$ by (1). The real sign of the quotient is therefore $(-1)^{(r-1)a/p}=\sigma^c$, a contradiction.

## 4. A bound on the exponent of the returning prime

The same cyclotomic value tests **all earlier powers of $q$ at once**. This gives an effective bound under a second condition on divisors. Assume throughout this section that **$B=R$**, so all successive gaps between divisors of $R$ have ratio at most four. Look for an increasing chain
$$
 1=d_0<\cdots<d_t=L,\qquad
 d_{j+1}\le3d_j,\quad 2d_j\mid q-1\ \text{or}\ 2d_j\mid q+1,\quad H\nmid 2d_j
$$
with the divisibility and exclusion conditions imposed at every entry. If
$$
 q+2L\le8RL,
$$
then failure forces
$$
 q^{b-1}|\delta|<\frac{\pi}{2B}. \tag{2}
$$
In particular, under these assumptions for fixed $P,Q,H,q$, **all sufficiently high powers give witnesses whenever the initial congruence holds**. The bound is explicit. It requires no theorem on logarithms.

**Why the same tests persist.** For $0\le i<b$, use roots $\alpha^{q^i},\beta^{q^i}$ and subscript $Hq^{b-i}$. Their cyclotomic factor is exactly $C$ by the prime-power substitution identity. The trace is integral and reduces to $P^{q^i}$ at every prime of $Q$, so coprimality persists. The discriminant is $\Delta U_{q^i}^2$, and the ratio at $q$ has unchanged order $H$. Keep the original angles $q^i\theta$, without normalizing the new trace to be positive. The residue test of §1 and the two sign tests of §2 use no positivity of the trace. In fact the common power at $q$ is always $W^{q^i}=W$. Thus
$$
 \operatorname{sgn}\cos(q^i H\theta)=\sigma,\qquad
 q^iH\theta=a_i\pi+\delta_i,\quad
 (-1)^{a_i}=\sigma,\quad |\delta_i|<\pi/(2B).
$$
Here $a_i$ is the nearest integer after division by $\pi$, and $\delta_0=\delta$. The last inequality follows by repeating the divisor argument at the sampled roots, using $U_{rHq^i}/U_{Hq^i}$ for the quotient.

**The two coordinates prevent a jump.** At each chain entry $d$, every prime factor of $U_{dq^i}$ and $V_{dq^i}$ is a square modulo $q$. Indeed use the residue test on the sampled roots at subscript $d$. The order at an odd prime dividing one of the sampled terms divides $2d$ and so differs from $H$. For the original $U_{dq^i}$ we must also include $U_{q^i}$, whose primes divide the sampled discriminant and pass by §1. None of these primes is $q$.

Hence the signs of the two terms equal their symbols. At $q$, Frobenius interchanges the original roots, so the residues of $V_{dq^i}$ stay constant and those of $U_{dq^i}$ alternate between $U_d$ and $-U_d$. Since $(-1/q)=-1$, this says the angles $d q^{i+1}\theta$ and $-d q^i\theta$ lie in the same open quadrant for $0\le i<b-1$.

Put $x=R\delta_i/\pi$, so $|x|<1/2$ by $B=R$. Since $q+1=2RH$, we have
$$
 \frac{(q+1)q^i\theta}{2\pi}=Ra_i+x.
$$
The quadrant condition therefore puts $dx$ within $1/4$ of an integer for every chain entry $d$. In fact $|dx|<1/4$ without further reduction. This holds at one, and each increase by a factor at most three leaves the absolute value strictly below $3/4$, too small to be within $1/4$ of any nonzero integer. Thus $|\delta_i|<\pi/(4RL)$.

Finally
$$
 \frac{q\delta_i-\delta_{i+1}}{2\pi}
 =\frac{a_{i+1}-qa_i}{2}.
$$
This is an integer by parity. Its absolute value is strictly below $q/(8RL)+1/(4R)\le1$. Hence $\delta_{i+1}=q\delta_i$. Iterating yields (2).

For instance take $P=1,Q=8,q=199$. The first index is $H=25$, and $B=R=4$. Use the chain $1,2,4,5,10$, whose doubled entries all divide 200. The size condition reads $199+20=219\le320$. But
$$
 \sin^2\delta=\frac{31 U_{25}^2}{4\cdot8^{25}}>\frac{1}{100},
 \qquad U_{25}=-18597632759.
$$
Thus $|\delta|>1/10$, while (2) at any $b\ge2$ would give $|\delta|<\pi/(8\cdot199)$. This proves the witness statement at every $25\cdot199^b$ with $b\ge2$.


In fact this example also admits a shorter proof for all $b\ge1$. Three divides $V_2=-15$ and the order at three is four, dividing $q+1$ and different from $H$. But $(3/199)=-1$, contrary to §1. The next example explains the use of the repeated-power test when these first checks pass.

### A case independent of coefficient parity

Suppose $H=4$, $q\equiv7\bmod8$ and $b\ge2$. For **all coefficient parities** the initial congruence now holds. Indeed for even $Q$ we have $8\mid Q^{n/\operatorname{rad}(n)}$ because $q^2\mid n$, and for odd $Q$ use the even-trace or odd-coefficient case of §1. Take $R=(q+1)/8$. Whenever the consecutive divisors of $R$ have ratios at most four, the second chain comes for free. Use $1,3$, since six divides $q-1$ or $q+1$, four divides neither two nor six, and $q+6=8R+5\le24R$.

In particular take $q=7$. For every complex-root pair in this note for which seven first occurs at four outside $\Delta$, failure at $4\cdot7^b$ for $b\ge2$ requires
$$
 7^{b-1}\frac{\sqrt{-\Delta}\,|U_4|}{2Q^2}<\frac{\pi}{2}
$$
by (2) and $|\sin\delta|\le|\delta|$. This leaves a computable finite list of exponents for each such pair.

For $(P,Q)=(11,113)$, $\Delta=-331$ and $(U_1,U_2,U_3,U_4)=(1,11,8,-1155)$. Here $\sin^2\delta=331\cdot1155^2/(4\cdot113^4)>1/4$, which rules out every $b\ge2$. The unscaled tests alone are consistent. The prime factors of $PQ\Delta,U_1,U_2,U_3,U_6,V_1,V_3,V_4$ belong to $\{2,11,23,109,113,331,631\}$, all squares modulo seven. The term $V_2$, where order four can occur, is excluded by the test. At $b=1$ one can check directly that $\Phi_{28}(\alpha,\beta)=V_{14}/V_2=1068234028337$ is positive, whereas failure would require a negative value by §1. Thus this pair has witnesses at every $4\cdot7^b$, $b\ge1$.

![At rank four the two chain entries are one and three. With the example coefficients the sine already exceeds the allowed size for every exponent from two onward.](angle-chain.svg)


## 5. Scope and checks

**Scope.** In particular for a fixed sequence, $B\ll_{P,Q} H^{C(P,Q)}$ by the standard lower bound for a nonzero linear form in logarithms of fixed algebraic numbers, applied to $H\log(\alpha/\beta)-2a\log(-1)=2i\delta$ with principal logarithms. See Baker and Wüstholz, *Logarithmic forms and group varieties*, J. reine angew. Math. 442 (1993), 19–62. This last consequence is separate from the elementary tests. A divisor $B$ can be much smaller than $R$, in which case the chain argument in §4 need not apply. The initial congruence must be checked for each exponent unless it follows from the displayed sufficient conditions. This argument does not handle $q\equiv1\bmod4$ or the case without an old prime.

**Examples.** At $P=4,Q=5$ the primes 359 and 1319 first occur at $H=18$ and 33, with $R=10$ and 20. Each satisfies the initial coefficient-prime conditions. But $V_{36}<0$ in the first case and $V_{132}<0$ in the second. Both contradict the required positive sign at even multipliers. This gives witnesses at every $18\cdot359^b$ and $33\cdot1319^b$, $b\ge1$.

![The divisor test at 1319 reaches a negative cosine at multiplier four.](divisor-angle.svg)

Run `python3 -B audit_divisor_angle.py` to check the examples, the initial congruences by integer recurrence and the angular deductions on finite grids. No priority or Lean verification is claimed. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
