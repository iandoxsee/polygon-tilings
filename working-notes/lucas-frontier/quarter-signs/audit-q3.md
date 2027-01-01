# Independent audit of the two differences at 2 and 3

**Verification status.** This mathematical audit is supplemented by two partial Lean checks in the [follow-up guide](README.md). The polynomial bound at 11 now replaces the initial local argument at this index.

**Finding.** I found no remaining defect in the binary proof in [q3.md](q3.md) or in the elementary treatment of odd parts $1,3,5$ for $Q=3$. I checked the imported arguments used for the arithmetic application at the level of the written proofs. They remain separate dependencies, especially the modular nonvanishing and the dyadic reciprocity calculations. This is a mathematical review, without Lean certification. The checks below concern $Q=3$, with even $P$, $3\nmid P$ and $P^2>12$, unless explicitly stated. I have not audited the universal base computations for the wider coefficient families.

## 1. Finite proof

I rederived the following points where a sign, scaling factor or projective endpoint could affect the proof.

* **Centering.** The argument in [distribution.md](distribution.md) gives integrality of $j$ for any odd level with at least two distinct primes. At $K=3\operatorname{rad}(m)$ this hypothesis always holds for the nontrivial step. Applying the sawtooth identity of [semiprime-proof.md, §2](semiprime-proof.md) gives the four-term relation. The Bernoulli corrections vanish because $64\mid\prod_{p\mid K}(p^2-1)$. For $(a,1)$, pairing $i$ with $-i$ gives the stated $-\sum iA(ai/v)$. In taking the difference at $a,ua$, use that $u$ is an odd unit at **all** prime factors of $K$. The odd lift at $m$ may have to be replaced by another lift to ensure this at $3$.
* **Folding.** In $T_{3m}(6b,u)$ the remaining denominator is $m$. Before excluding multiples of 3, the last quarter of a period cancels the first quarter in the next by $j\mapsto 2m-j$. Removing multiples of 3 uses $j=3k$ and gives $T_m(6b,u)$. Thus the $\delta_2\delta_3$ hypothesis does imply invariance of $d$ on each affine gcd class.
* **Projective change of variables.** At $z=-1$ the second argument of the second summand of (1) is infinity. Swap gives $f(2+2/a)$ with $a=x-1$. At $z=0$ the term $F(x,1)$ contributes $d(1-x)$ and $F(2x,-1)$ contributes $d(1+2x)$. On setting $y=1-x$, the former becomes $d(y)$, which is essential. All maps used are invertible projective maps in every slot at primes $\ge5$.
* **Cycle.** For $y$ outside the second special cycle, $y/(y-1)$ and $y$ detect the same zero or infinity event. The event for $3-2y$ occurs at $3/2$, exactly one step before zero. In the first cycle the three entries remain distinct at 5. A non-special value exists at every prime $p\ge7$ as $p+1>6$. Taking empty sets in the cycle rule is therefore valid except for the explicit condition on 5. The conclusion allows a bit supported on the units of the 5-slot. Setting this bit equal to zero without further argument would be incorrect.
* **Largest prime.** The incidence proof in §4 is sound. The exceptional stabilizer at zero has order at least six. Under $p\nmid |H|$, the fixed point sum forces its index to be one or two, conflicting with its orbit size at least seven. The calculation is over the algebraic closure, where a semisimple nonscalar projective matrix has two distinct eigenlines. For each smaller odd prime $l$, even $l+1$ is strictly less than $p$, so raising a lift to the stated product does keep order $p$ at $p$. Any such word fixes the other slots. Its change in $f$ depends only on the unchanged 5-slot, so its odd order forces exact invariance. Conjugation preserves this property. An order-$p$ element alone need not be transitive, but the second conjugate supplies the missing point. The argument avoids assuming anything false about the subgroup at 5, where an exhaustive search gives no order-five element.

### Direct proof of the boundary rule

Let $B=A(2t)-A(t)=A(t+1/2)$, with the argument understood as a variable. Write $J_K(c,e)$ for $j(c,e)+j(e,c)$. By the oddness of $K$ and the substitution $i\mapsto 2i$,
$$
 J_K(c,e)=\frac12\sum_{v\mid K}\mu(K/v)v\sum_{i\bmod v}B(ci/v)B(ei/v)\pmod2 .
$$
Each summand after pairing $i,-i$ is integral at two, since $B$ at an odd denominator has odd denominator. The formula thus also defines $J_L$ at a single odd prime, even where $j_L$ might have half-integral terms.

Write $K=pL$ and take $e=ph$ for an infinity slot at $p$, with $p\nmid h$ by choice of representative. In the following identities $c/p$ within $J_L$ is division modulo $L$. Choose $c'$ equal to zero at $p$ and equal to $c$ modulo $L$. Distribution of $B$ over the $p$ lifts at every divisor of $L$ gives
$$
 \begin{aligned}
 J_K(c,ph)&=pJ_L(c,h)-J_L(c/p,h),\\
 J_K(c',h)&=pJ_L(c/p,h)-J_L(c,h).
 \end{aligned}
$$
In the first line the lift sum is on the first factor since $p\nmid c$. In the second it is on the other factor since $p\nmid h$. These two expressions agree modulo two. This replaces infinity by zero while multiplying the other coordinates by $p$. Iterating leaves the zero at 3 unchanged, and the affine gcd class depends only on the set of former zero or infinity slots. This proves (3) directly.

On an affine input, $J_K(a,1)$ is the quarter autocorrelation. Indeed at $0<i<v/2$ the paired contribution is the parity product of $i$ and the centered residue of $ai$ modulo $v$. Only odd $i=v-2j$ survive. The centered residue of $-2aj$ is odd exactly when $v/4<[aj]_v<3v/4$ for the least nonnegative residue $[aj]_v$. Möbius summation keeps precisely the unit positions at $K$.

### The case $3\mid m$ also follows from this binary theorem

For the Lucas application when the odd part $m>3$ contains 3, the required sign is $\delta_2T_m$, with no $\delta_3$. If $m$ is a power of 3 project to 9. Otherwise project to the radical $3k$. For $k>5$ the folding computation gives
$$
 \delta_2T_{3k}(6b,u)=\delta_2\delta_3T_k(2b,u),
$$
nonzero somewhere by the binary theorem on $k$. At $k=5$ the residual level is 15. At levels 9 and 15 the two bits $T(1,7),T(2,7)$ are $(1,0)$ and $(0,1)$ respectively. Thus one can dispense with the separate doubling-period proof for these indices.

## 2. Imported nonvanishing

The last step of the binary proof needs only the fact that $F$ cannot ignore the largest prime coordinate. This follows directly from [Mixed digits §§3–4](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/mixed-digit.md). If $F$ ignored one coordinate then toggling that prime would cancel every middle-edge bit in the signed path sum. This avoids using the intermediate quotient argument from §2 of that source. An equivalent verification follows from the [semiprime appendix](semiprime-proof.md) by replacing its two-prime product with $\prod_{l\mid K}(l^2-1)$ and using all subsets of primes for the shears.

The endpoint contributions in the path formula have affine dependence on the shear parameter, hence vanish on taking at least two differences. The mixed sum is in $(1/12)\mathbb Z\cap4\mathbb Z_{(2)}$, so multiplying by three puts it in $4\mathbb Z$. The holomorphic exponential in the argument is invariant on the principal subgroup and has a meromorphic sixteenth power at cusps, hence is meromorphic there. The unique minimum Euler rate $1/(2K)$ occurs for $v=K$ at the full subset of primes. The linear coefficient of the normalized square is a unit above two. The bounded-denominator argument, after multiplication by a power of the modular discriminant, then gives the stated contradiction. This review uses the signed path calculation and standard eta transformation and integral Fourier basis theorems as mathematical inputs. I did not verify the exact published theorem numbering of the latter.

## 3. A self-contained Jacobi step for the return theorem

One can avoid relying on an external evaluation of Lucas symbols in the even-$P$ case of [Return](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/return-rank.md). Let $T$ have coprime coefficients $A$ even, $B$ odd with $A>0$, $A^2>4B$. For coprime positive odd $u,v$,
$$
 \left(\frac{T_u}{T_v}\right)=
 \left(\frac uv\right)^\kappa,
 \qquad \kappa=[B\equiv1\pmod4].
$$
Indeed $T_v\equiv(-B)^{(v-1)/2}\bmod4$ by recurrence, so its sign in quadratic reciprocity is the sign for $v$ raised to $\kappa$. Also $(B/T_v)=1$ by $T_v\equiv A^{v-1}\bmod |B|$ and reciprocity. For negative $B$ use the extra $(-1/T_v)$, which cancels the reciprocity sign when $|B|\equiv3\bmod4$. The companion matrix $M$ satisfies $M^v\equiv T_{v+1}I\bmod T_v$ and $T_{v+1}^2\equiv B^v\bmod T_v$ by determinant. Thus $T_{u+2v}\equiv B^v T_u\bmod T_v$ and $T_{-u}=-B^{-u}T_u$ in this ring. Reduce the odd index $u$ to $\pm t$ modulo $2v$ with $0<t<v$, then use reciprocity and descend to denominator index 1. The only terminal zero residue occurs at denominator index 1. Coprimality of the values follows by the same matrix Euclidean algorithm. This proves the formula.

For even $u$ apply the odd formula to $u+v$, using $T_{u+v}\equiv T_{v+1}T_u\bmod T_v$. The extra factor $(T_{v+1}/T_v)$ is independent of $u$. Taking the quotient for $a$ and $ar$ with odd $r$ therefore gives $(r/v)^\kappa$ for either parity of $a$, as required at the sampled coefficients $A=V_d$, $B=Q^d$. The remaining divisor pairing of the return argument is valid because its rank $H>2$ either has an odd prime factor, or $4\mid H$.

## 4. Imported arithmetic and small indices

I reviewed [Common quarter](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/common-quarter.md) and [Critical quarter](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/critical-quarter.md) at $Q=3$.

* In Common quarter the sign character of $C$ is the real character of conductor 12. For the odd-index treatment one may choose $u\equiv\pm1\bmod16$ so it fixes that character while preserving any prescribed unit class modulo $m$ if $3\mid m$. If $3\nmid m$ one can impose $u\equiv1\bmod48$, treating a possible old prime over the sole prime factor of $m$ as well. The sign permutation on a character coset has size $2\varphi(ms)$, and its cycle length divides $\varphi(ms)$ by the condition modulo 16. At a reduced odd level after canceling a common factor of $x$, either the character descends or the full norm sign suffices. For $m=3^j$, the old prime 3 cannot divide the norm and removal of its entire power reduces the test to level 8 with norm positive. This gives a direct specialization of §4 also when $3\mid m$, bypassing the separate older odd-index inputs.
* In Critical quarter the normalized square $c^2$ is $3\bmod4$. The leading valuation $e/2$ of $c-1$ comes from $i-1$ since $c/i$ lies at odd conductor and is 1 modulo two. The cross term of the correcting square contributes at order $3e/2+1$ precisely when $e=4$. In the $e\ge8$ case the odd exponents $3e/2+1$ and $e/2-1$ sum to $2e$. In the truncated derivative the even values of $k$ give order at least $4(d/2-1)\ge d-1$ for $d=e/2\ge4$. The surviving odd values yield $Z/(1+Z^2)$. The passage to the real uniformizer preserves the leading derivative because its linear coefficient is one. The real and finite-place arguments here still require the global reciprocity and cyclotomic facts used by the source.
* In §6 of q3.md the $m=1,3,5$ cyclotomic expressions follow by applying $\Phi_{2m}$ to $\alpha^s,\beta^s$. For $m=5$ the smaller coprime-to-3 factor is forced to be 1 by the sum modulo 3. The contradiction uses $(3q-1)^2-(5(q+1)^2-4)=4q(q-4)>0$ and $5(q+1)^2-4-(2q+1)^2=q(q+6)>0$. Since $q=3^s\ge9$, the only square roots of unity modulo $q$ are $\pm1$. This check uses $Q=3$ specifically.

## Reproducible checks

Run [audit_q3.py](audit_q3.py) with Python 3.10+ and assertions enabled. I obtained order-$p$ words at all 165 primes from 7 through 997 and confirmed by exhaustive search that 5 has none. The checker used 3,336 projective inputs to evaluate $J$ from its paired $B$-product and compare it to the moved affine value and the quarter autocorrelation. It also checked 184,972 sampled-symbol cases and 12,104 odd-level real character and norm pairings. These calculations are independent checks of selected steps.

## 5. A sharper cutoff for $Q=3$

**Proposed strengthening.** The proof for $Q=3$ can reach **every $n\ge6$**, and $6$ is sharp uniformly in $P$. All extra indices use elementary arguments. This avoids extending any of the local comparison theorems below their stated thresholds. The last step was added in the follow-up review.

* At $n=6$, $C_6=P^2-9$ is positive, odd and prime to 3. A square would give $(|P|-Y)(|P|+Y)=9$, forcing $|P|=5$ or 3.
* At $n=8,12$, the $m=1,3$ arguments apply unchanged with $s=4,2$ respectively.
* At $n=10$, use $m=5$ and $s=1$, so $V=|P|$ and $q=3$. Although $s$ is odd, $V$ is even with $V^2\equiv1\bmod3$, the only information needed in the factorization. One gets $4V^2=5(3+1)^2-4=76$, impossible.
* At $n=7$, $C_7=P^6-15P^4+54P^2-27\equiv5\bmod8$, excluding both squares and seven times a square.
* At $n=9$, $C_9=V_3^2-27$ is prime to three. A square gives two positive factors of 27 adding to $2V_3$, forcing $V_3=14$ or $6$. But $V_3=|P|^3-9|P|\ge28$ after normalizing the sign.
* At $n=11$, $C_{11}=P^{10}-27P^8+252P^6-945P^4+1215P^2-243$ is $5\bmod8$ when $4\mid P$, excluding both squares and eleven times a square. For $P\equiv2\bmod4$ the residue is 1 modulo 8, excluding eleven times a square. Write $b=|P|$. Then $b\ge10$ since $P^2>12$ and $3\nmid P$. Set
$$
 R=b^5-27b^3/2+279b/8.
$$
The fractional part of $R$ is either $1/4$ or $3/4$. Direct expansion gives
$$
 R^2-C_{11}=27b^4/8+81b^2/64+243>0.
$$
To see that $C_{11}>(R-1/4)^2$, put $t=b-10\ge0$. Then
$$
 64(C_{11}-(R-1/4)^2)
 =32t^5+1384t^4+22928t^3+177359t^2+605896t+595504>0.
$$
Thus $R-1/4<\sqrt{C_{11}}<R$, with no integer in this open interval. This excludes the last possible square.

At $(P,Q)=(4,3)$ one has $U_5=(3^5-1)/2=121$, so the uniform cutoff cannot go below 6. [The finite checker](sharp.py) compares the seven cyclotomic formulas to the recurrence over 23,331 cases.
