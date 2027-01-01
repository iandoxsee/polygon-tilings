# Arithmetic transfer at the square class of 15

Paper argument for independent review. Use the [Common quarter](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/common-quarter.md), [Critical quarter](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/critical-quarter.md) and [Return](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/return-rank.md) drafts at a526915. The binary conclusions below are necessary conditions for failure of the Lucas witness. They do not assume nonvanishing of the proposed binary tests.

## 1. Statements

Take $P$ even, $Q=15v^2$ with $v$ positive odd, $\gcd(P,Q)=1$ and $P^2>4Q$. We may assume $P>0$ by sign symmetry. Let $n=2^a m\ge13$ with $m>3$ odd and $5\nmid m$. Put
$$
 s=\begin{cases}5&3\mid m,\\15&3\nmid m,\end{cases}
 \qquad t=sm,\qquad d=\operatorname{rad}(m),\qquad K=sd,\qquad
 D_s=\prod_{\ell\mid s}\delta_\ell
$$
with products over primes. Thus $D_{15}=\delta_3\delta_5$. Use the floor words $W_N$ and differences $T_N(x,u)=W_N(xu)+W_N(x)$ of [the argument for 5](q5.md). Suppose no prime outside $P^2-4Q$ first divides $U_n$ to odd order there.

**In all cases** $\delta_2 D_s T_m=0$ identically, and likewise at $d$. These are the stated theorems of Common quarter for $4\mid P$ and Critical quarter for $2\parallel P$, plus reflection projection. The following table gives the extra implications proved below.

| Condition | $a=0$ | $a=1$ | $a=2$ | $a\ge3$ |
|---|---|---|---|---|
| $4\mid P$ | base | odd | eight | eight |
| $2\parallel P$ | odd | odd | base | eight |

* **Base** means we only use the common implication above.
* **Odd** means $D_s T_d(x,u)=0$ for every $x$ and every odd unit $u$ at $d$, without the doubling difference. For $2\parallel P$ this holds even at $m$.
* **Eight** means $W_{8K}(b)$ is constant on each gcd class modulo $d$ among **all odd $b$ divisible by $s$**, without a restriction at 2. The same holds with $(d,K)$ replaced by $(m,t)$. In particular the gcd conclusion needed at $b\equiv1\pmod{16}$ in the argument for 5 is available.

There is a useful simplification if $3\mid m$ and $5\nmid m$. The extra conclusions, whenever available, are exactly the hypotheses of the binary steps of the [argument at 5, §§3–6](q5.md), including the base implication. Thus these cases with a non-base entry need no new binary theorem. For $5\mid m$ Common quarter §5 and [the theorem at 3](q3.md) already apply, except for $m=5$. The odd parts $1,3,5$ are covered by [the elementary calculations](smooth.md#2-elementary-residual-indices).

## 2. Units, signs and finite places

Let $M=m$ when $a=0$ and $M=2n$ otherwise. Take $X=\zeta_M$, $\xi=X+X^{-1}$, $C=P/(v\sqrt{15})$, $L=2^c t$ with $c=\max(2,a+1)$, and work in the maximal real field of level $L$. The quadratic character $\chi$ of $C$ has conductor 60. Pair comparison elements by Hilbert reciprocity with
$$
 E_L(y,u)=\zeta_L^{y(1-u)/2}
 \frac{1-\zeta_L^{yu}}{1-\zeta_L^y}
$$
for odd $y$ prime to $s$ and nonzero modulo $m$, and $u$ a positive unit modulo $L$. All real signs below are bits. The sign of this unit at embedding $j$ is the change of the floor at $jy/L$. The multiplier can be prescribed arbitrarily modulo $m$.

For $a\le1$ we use $u\equiv1\pmod8$. For $a\ge2$ we allow arbitrary odd $u$ at 2. Always arrange $\chi(u)=1$ by choosing $u\bmod5$, since the 5-component of the character is nontrivial and 5 is missing. In the special low-index case $a\le1$, $m=p^j$, $p\nmid15$, choose $u\equiv1\pmod{8s}$ instead, possible since $s=15$.

**Signs.** The norm of $E_L$ is positive, and the product of its signs on $\chi=-1$ is positive too. For unit $y$ consider the lift set
$$
 (\mathbb Z/2L)^\times/\langle L-1\rangle .
$$
Two elements above each real embedding have opposite values of $\sin(\pi jy/L)$, since $y$ is odd. Multiplication by $u$ respects these pairs and the character cosets. Its permutation sign on a coset is the product of the sine-ratio signs there, since permutations of whole pairs are even. Each coset has size $2^{c-2}\varphi(t)$. The order of $u$ divides $\operatorname{lcm}(2^{c-1},\lambda(t))$, where $\lambda$ denotes the exponent of the unit group. Since $15\mid t$, $v_2(\varphi(t))\ge3$ and $v_2(\lambda(t))<v_2(\varphi(t))$. Thus the order divides the coset size with even quotient. If $y$ is nonunit descend to $t'=t/\gcd(t,y)$, still divisible by 5. When the character descends, $15\mid t'$ and the same argument applies. Otherwise each coset selects half of every fiber and the full lower norm is positive. This last norm assertion follows either by the full lift permutation count (size $2^{c-1}\varphi(t')$) or by the dyadic norm calculation of Common quarter §2. It also works for odd parts $t'>1$ without the factor 5.

**Odd places.** The comparison elements below use
$$
 R=1+C/\xi,\qquad H=(\xi+C)/(\xi+2).
$$
Their odd valuation checks are those of Common quarter §1. In detail, $P^2-Q\xi^2$ at the original real level $n$ has norm the homogeneous cyclotomic factor, with one degree-one place over each odd prime of the norm because the integral generator $\xi^2-2$ has a specified residue. Such a prime misses $Q$. Outside the index its valuation is even under failure. For an index prime the reduced order is $n/p^{v_p(n)}$, and Return excludes orders above two. Only $m=p^j$, $a\le1$ remains. Opposite factors $C\pm\xi$ cannot vanish together at odd places with $\xi$ a unit. The denominator $\xi+2$ is a unit because $-X$ has order with at least two prime factors. The only possible odd vanishing of $\xi$ is at $a=1,m=p^j$ above $p$. For $p\nmid15$ our choice $u\equiv1\bmod 8s$ makes $E_L$ reduce to one there, since the root reduces to order $4s$ and $y$ is odd. For $p=3$ the prime is a pole of $C$, and $\xi$ has uniform valuation one in the full field there.

Over odd primes of $Q$ any pole orders are uniform. The product of odd symbols against a unit with such a uniform valuation is trivial by the positive full norm outside the conductor. Inside the conductor remove the entire prime power. The remaining level is $2^c t'$ with $t'>1$ since $15\mid t$. The removed part is totally ramified also in the real field, and reduction gives a conjugate of the same sine unit at the remaining level. Its full norm is positive by the preceding argument if $t'\nmid y$, and otherwise by even relative degree over level $2^c$. Thus the aggregate residue symbol is trivial by finite-field norms. Here the hypothesis of uniformity comes from $C^2$ being rational and $C$ having negative valuation at primes of $Q$.

## 3. The odd conclusions

For $4\mid P$, $a=1$, pair $R$ itself with $E_L$. Since $R\equiv1\pmod4$ dyadically, the local extension is split or unramified there. The sign is the sum of the $\chi$ bit and the cosine word at $4m$. Hence the cosine word pairs to zero. Remove the primes of $s$ by the norm formula of Common quarter §2, and project $m$ to $d$ by folding the quarter interval. Precisely as in [the argument for 5, §2](q5.md), this gives $T_{4K}(sx,u)=0$ for $x$ odd, $d\nmid x$, $u\equiv1\pmod8$ free on the units modulo $d$. The lifting details are in §5 below. Since $W_{4K}(b)+W_{4K}(b')=j(2b,1)+j(2b',1)$ at equal gcd and $b,b'\equiv1\pmod8$ by [§3 there](q5.md), this makes $j(2sx,1)$ constant on each affine gcd class modulo $d$. Indeed for any $x\bmod d$ we can arrange $sx\equiv1\pmod8$. The identity $j(2sxu,1)+j(2sx,1)=T_K(4sx,u)=D_sT_d(4x,u)$ proves the assertion. The argument is independent of the number of missing primes in $s$.

For $2\parallel P$ and $a=0,1$, put $C=2c_0$ so $c_0^2\equiv3\pmod4$. **Pair $H$ itself** with $E_{4t}$. Its sign is just $\chi$. By Critical quarter §§2–4 at ramification index two, $H$ has dyadic digit $b_s$ at depth three, where $b_s=1/(z^s+z^{-s})$ for $z=\zeta_t$ reduced at two, if $X=w$ or $iw$ and $w=z^s$. These choices of $X$ have the required exact order and may replace the original primitive root, by the norm and finite-place argument above. The linear digit of $E_{4t}(y,u)$ is $L(E_t(2y/4,u))$ with division modulo $t$ and $L$ now denoting the odd-level digit map. The constant bit $(1-u)/2$ vanishes by the congruence at 2. Applying the local trace rule and Critical quarter §2 (1) gives
$$
 0=\operatorname{Tr}(b_s L(E_t(y/2,u)))
 =\prod_{\ell\mid s}\delta_{\ell^{-1}}T_m(y/2,u).
$$
The argument of $T_m$ ranges freely over nonzero residues modulo $m$. Inverting the multipliers just translates the function. Projection to $d$ gives the stated conclusion.

## 4. Stopping at conductor eight

Take $a\ge2$. For $4\mid P$ pair $R$ itself. As above the cosine sign $Q_M$ pairs to zero. For $2\parallel P$ put $i=\sqrt{-1}$, $\xi'=iX+(iX)^{-1}$, and use
$$
 R'=R\frac{\xi'}{\xi'+2}.
$$
Here $iX$ also has order $M$ since $8\mid M$. Both $\xi'$ and $\xi'+2$ are units, by the orders of $X^2$ and $-iX$. Write $C=2c_0$ with $c_0^2\equiv3\pmod4$. Since $c_0/i$ is in the odd cyclotomic field and its square is one modulo four, it is one modulo two at dyadic places by unramifiedness. Thus $c_0\equiv i\pmod2$. Also $\xi'\equiv i\xi\pmod2$, whence $C/\xi\equiv 2/\xi'\pmod4$. This is the essential correction. It gives $R'\equiv1\pmod4$ at two. Its sign, apart from $\chi$, is
$$
 Q_M(j)+Q_M((1+M/4)j).
$$
Consequently this difference of cosine signs pairs to zero without evaluating any higher local digits.

All these sign pairings are stable under translation of the sign word, since $y$ may be multiplied by a unit. Constants pair trivially. For $H$ divisible by eight and with odd part $m$ put $V_H(j)=[\sin(2\pi j/H)<0]+[j=3\pmod4]$. The quarter turns of Common quarter §3 give, up to constants,
$$
 \delta_{1+H/4}Q_H=V_{H/2},\qquad \delta_{1+H/4}V_H=V_{H/2}.
$$
Here $V_{4m}$ is defined by the same formula. For $4\mid P$ start with $Q_M$, and for $2\parallel P$ start with $V_{M/2}$. Whenever $M\ge8m$ in the first case or $M/2\ge8m$ in the second, we can stop with $Q_{8m}$ or $V_{8m}$. The latter is a translate of $Q_{8m}$ up to a constant, by changing $j$ to $(1+2m)j$. Thus the eight conclusion follows from §5.

## 5. Passing to the smaller conductor

For $A=4$ in §3 or $A=8$ in §4, the sign $Q_{Am}$ pairs trivially with $E_L(y,u)$. Norming through excess powers of two produces $E_{At}(y,u)$ up to a global sign, by multiplying the two lifts at each step. This sign is harmless since the weight of the cosine word at $Am$ is $\varphi(Am)/4$, even for $A=8$. For $A=4$ there are no excess powers. Removing each missing $\ell$ then introduces a difference at $\ell^{-1}$ by multiplying all lifts and dividing out the nonunit lift. We obtain
$$
 D_s T_{Am}(x,u)=0
$$
for arbitrary odd $x$ with $m\nmid x$, since $y$ is free modulo $Am$ and can be lifted prime to $s$. Inverting the difference directions has again been absorbed in $x$. The multiplier $u$ is free modulo $Am$ for $A=8$, and free at the odd level with $u\equiv1\pmod8$ for $A=4$. The imposed choices modulo missing primes have no effect here. To make this precise, $T_{Am}$ in its second input depends at most on the residue modulo $2Am$, and this precision is compatible with every choice above.

For $k=m$ or $d$ replace $x$ by $(m/k)x$. The floor difference summand is even in the position and periodic modulo $Ak$ with the same unit restrictions, since $k$ and $m$ have the same prime support. Full periods cancel and the quarter folds onto the same quarter for either odd multiplier class modulo four, by reflecting the last quarter when necessary. Endpoints at the half and quarter are nonunits at these levels. The same argument, now omitting the multiples of the primes of $s$ by inclusion-exclusion, gives
$$
 T_{Ask}(sx,u)=D_sT_{Ak}(x,u)=0 .
$$
Indeed a subset with product $h\mid s$ contributes the change at $hx$ after folding by $s/h$. This identity is also valid for $A=1$ with nonintegral quarter and half endpoints. At $A=8$, two arguments divisible by $s$ in the same gcd class modulo $k$ can be matched modulo $16sk$ by multiplication by $u$ chosen as above. The residue at $s$ is immaterial. For $k\mid x$ one can directly fold all the way to 8. Namely
$$
 T_{8sk}(sk b,u)=\prod_{\ell\mid sk}\delta_\ell T_8(b,u).
$$
The product includes $\delta_3\delta_5=0$ on even functions modulo eight, since $3=-5$ and $3^2=1$ there. This proves the gcd assertion also on the zero stratum. At $A=4$ only arguments congruent to one modulo eight are needed, and the zero stratum then consists of a single residue modulo $8sk$.

## 6. Limits of this transfer

For $4\mid P$, $a=0$, the cosine word already lives at odd level $m$, whereas $\sqrt{15}$ needs the extra factor four in the field conductor. The dyadic norm on the sine unit gives a cosine quotient, inserting the doubling difference as in Common quarter §2. For $2\parallel P$, $a=2$, the correction in §4 gives $V_{4m}$, which descends to the odd level by Common quarter §3. This again inserts the doubling difference. Neither calculation above gives the extra eight condition in these two cases. This is a limitation of the proof, not evidence of an actual failure.

## 7. Checks

[The independent arithmetic checker](check_q15_arithmetic.py) compares 1,251 full-level cosine pairings with the smaller-conductor floors, checks the same number of character-sign products and full norms, and makes 520 zero-stratum checks. At low levels it adds 96 checks of the alternative sign expression $Q_m(j)+Q_{4m}((m+4)j)$ against the odd conclusion. This expression arises from the same circular correction as §4 when $X=w$ or $iw$, since $iw=\zeta_{4m}^{m+4}$. The proof in §3 uses the depth-three calculation directly. These finite checks do not establish the imported number-field arguments.
