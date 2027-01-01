# Audit and extension of the second splitting

This note amends [the first transfer draft](transfer.md). It checks the arithmetic hypotheses at the points where they change. The inputs [Common quarter](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/common-quarter.md), [Critical quarter](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/critical-quarter.md), [Return](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/return-rank.md), [universal bases](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/universal.md) and [the two-difference proof](q3.md) remain research drafts. The argument below has no Lean verification.

## Result and correction

Retain the hypotheses of the first draft. Thus $P>2v$, $2\parallel P$, $Q=v^2$, $v$ odd and positive, $\gcd(P,v)=1$. Negating $P$ does not affect the conclusion. Put $B=(P+2v)/v$, $C=\sqrt B$, $D=\operatorname{sf}_{\rm odd}(v(P+2v))$. At $n=2^a m\ge13$, $m>3$ odd, write $s$ for the product of primes of $D$ absent from $m$. The sufficient sign test in the first draft applies **at every $a\ge0$** in all three rows, including Middle. Equivalently the combined coefficient condition is
$$
 8\mid P+2v \quad\text{or}\quad
 v_2(P+2v)=2,\quad (P+2v)/(4v)\equiv3\pmod4.
$$
For the first branch at odd $n$ we prove the stronger sufficient condition
$$
 \prod_{\ell\mid s}\delta_\ell T_m(x,u)=1
 \quad\text{for some }x,u.                                      \tag{A}
$$
In particular a successful test with an additional $\delta_2$ suffices, since differences commute and preserve an identically zero function.

The preliminary example $(30,1)$ already has $v_2(B)=5$, putting it in Large. It illustrates why $D=1$ does not force $P+2v$ to be a square. The new Middle extension includes $(6,1)$ and $(22,1)$.

## 1. Why a second choice of root helps

Suppose $a=0$ and $8\mid P+2v$. Work in $K=\mathbb Q(\zeta_{8t})^+$, $t=ms$, which contains $C$ by its conductor. Write $z=\zeta_t$, $w=z^s$, $i=\zeta_8^2$. Take
$$
 X_0=w,\qquad X_1=iw,\qquad \xi_j=X_j+X_j^{-1},\qquad
 W_j=(\xi_j+C)/(\xi_j+2),\qquad U=W_0/W_1.
$$
Both $X_j^4=w^4$ have order $m$, while their squared traces differ by the sign of $w^2+w^{-2}$ after subtracting 2. Thus
$$
 v^2(C^2-\xi_0^2)(C^2-\xi_1^2)=P^2-v^2(2+w^4+w^{-4})=Z .
$$
Both denominators $\xi_j+2$ are units since $-X_j$ has order $2m$ or $4m$. Since $|C|>2$ at every real embedding, both $W_j$ have the sign of $C$ there and $U$ is totally positive.

Under witness failure $Z$ has even valuations at odd places except possibly over $p$ when $m=p^b$, as in the first draft. Away from $v$ and this exception the factors $C^2-\xi_j^2$ cannot vanish together. Indeed $w^2+w^{-2}$ cannot vanish at an odd place since $w$ has odd order. The traces are units there since $\xi_0$ never vanishes at an odd place and $\xi_1$ can vanish only at the exceptional prime. Thus $C+\xi_j$ and $C-\xi_j$ cannot vanish together either. Over $v$ the poles cancel in $U$. Hence $U$ has even valuations at odd places with the indicated possible exception. For $m=p^b$ require $u\equiv1\pmod{16s}$. The sine unit $E_{8t}(x,u)$ of Critical quarter, taken with $x$ odd, coprime to $s$ and nonzero modulo $m$, reduces to one at $p$. Its denominator stays nonzero since the dyadic component survives. This removes the exceptional symbol with no restriction on $u$ modulo $m$.

## 2. A single odd digit

Use valuation normalized by $v_{\mathfrak p}(2)=4$ in each dyadic completion of $K$. As in Critical quarter §2, one can compute in the full cyclotomic extension above it, unramified or split. Write $\theta=\zeta_8$, $\pi=\theta-1$ and take the real uniformizer
$$
 \lambda=(\theta w+\theta^{-1}w^{-1})/(w+w^{-1})-1.
$$
Then $\lambda=\pi+O(\pi^2)$ since $w+w^{-1}$ is a dyadic unit. Put $b_s=1/(w+w^{-1})$ in the residue field, lifting it from the unramified odd level. The following expansions are sufficient:
$$
 2/\pi^4\equiv1\pmod{\pi^2},\quad
 \xi_1-\xi_0\equiv\pi^2\xi_0\pmod{\pi^4},\quad
 C-2\equiv-2\pmod{\pi^6}.
$$
The first follows from $(1+\pi)^4=-1$, the second from $i=1+2\pi+\pi^2$ and $i^{-1}=-i$, and the third from $v_2(B)\ge3$. In particular
$$
 U-1=\frac{(C-2)(\xi_1-\xi_0)}{(\xi_0+2)(\xi_1+C)}
 \equiv b_s\pi^6\equiv b_s\lambda^6\pmod{\lambda^8}.
$$
The last equality uses the even exponent 6, so the possible linear correction to the unit $\lambda/\pi$ disappears. Choose $b'$ lifting $\sqrt{b_s}=b_{s/2}$ at the odd level, with halves taken modulo $t$. Then $(b')^2-b_s$ is divisible by two, and
$$
 \frac U{(1+\lambda^3 b')^2}
 \equiv 1+\lambda^7 b_{s/2}\pmod{\lambda^8}.
$$
The depth-seven coefficient comes from the cross term $2\lambda^3 b'$. No choice of a square root of the rational parameter $B/8$ in the unramified field is needed.

## 3. Pairing

Apply the depth-seven and depth-one Hilbert rule of Critical quarter §2 to $U$ and $E_{8t}(x,u)$. The latter has linear digit $(1-u)/2+L(E_t(2y,u))$ modulo squares, $y=x/8\pmod t$, by §4 there. Impose $u\equiv1\pmod{16s}$ in every case. This removes the constant bit and leaves $u\bmod m$ arbitrary. All real and odd symbols are trivial by §1. Thus global reciprocity gives
$$
 \operatorname{Tr}(b_{s/2} L(E_t(2y,u)))=0,
$$
where the trace sums absolute binary residue traces over dyadic places of the real odd level. As $K$ is totally ramified of degree four over that level at two there is no extra residue multiplicity. Translating by doubling and using Critical quarter §2, equation (1), this gives
$$
 \prod_{\ell\mid s}\delta_{\ell^{-1}} T_m(4y,u)=0.
$$
All required nonzero arguments modulo $m$ lift by CRT. Reversing difference multipliers merely translates the output. This proves (A).

## 4. Checks on the original transfer

* The ambient congruence $2\parallel P$ and $Q=v^2$ give positive real discriminant and coprimality, as required by Return. Return is used only when the reduced order exceeds two at an odd index prime. In that case the prime cannot divide $P$, $v$ or the discriminant, since such primes have order at most two or are excluded from $Z$. The exact-valuation argument outside the index is always at the original level.
* At $X$ of order $4n$, the reduction of $X$ still has order divisible by four at odd places. Thus $\xi=X+X^{-1}$ vanishes only when the remaining order is four, and $\eta=X^2+X^{-2}$ vanishes only when it is eight. For $n=p^j$ the former zero has valuation one in the full cyclotomic field, since the ambient conductor adds no further $p$-power. The comparison with $\varphi(p^j)/2>1$ therefore survives. In the second case $n=2p^j$ the possible old zero requires $p\mid P$, hence $p\nmid D$ and the congruence at $16s$ does not constrain the multiplier's class at $m$.
* In Large or even-index Middle, Common quarter §§2–3 use only the bound on $v_2(C)$, the sign character from $C$, $M=2^{a+2}m$, and the quotient's even odd-place valuations or trivial local pairings. In Critical the congruence $B/4\equiv3\pmod4$ forces $D\equiv3\pmod4$. Consequently $C/(2i)$ lies in the odd conductor field. At dyadic places its square is one modulo four, implying the element is one modulo two by unramifiedness. These are the local hypotheses of Critical quarter §§2–3. For $e=4$ the character can be made trivial on the sine multiplier by choosing its sign modulo 16, since the conductor is $4D$ with $D\equiv3\pmod4$. The extra restriction at $p\mid P$ above already kills the character. The poles at primes of $v$ remain uniform because $C^2$ is rational and $\gcd(P,v)=1$.
* The present review does not certify the separate modular nonvanishing or universal-base calculations.

## 5. Eliminating the small odd parts for Q=1 without universal bases

Assume here just $Q=1$ and $P>2$ even. Write $V_j=\alpha^j+\beta^j$, so $V_{2j}=V_j^2-2$. For $n=2^a m\ge13$ with $m=1,3,5$ put $s_0=2^{a-1}$ and $V=V_{s_0}$. It suffices to show the homogeneous cyclotomic factor after removing all index primes is nonsquare.

For $m=3$ the factor is $V^2-3$, between $(V-1)^2$ and $V^2$. It is odd and prime to 3 since $s_0\ge2$ and $V_2=P^2-2\equiv\pm1\pmod3$, preserved on doubling. For $m=5$ the factor $V^4-5V^2+5$ is strictly between $(V^2-3)^2$ and $(V^2-2)^2$. It is odd and prime to 5 since $V_2\equiv-2,-1,2\pmod5$, a set preserved on doubling. These formulas follow by substituting $\alpha^{s_0},\beta^{s_0}$ into the factors of orders 6 and 10.

For $m=1$ the factor is $V\equiv2\pmod4$. We show $V/2$ is nonsquare even for $n=8$. Put
$$
 x=V_{s_0/4}/2>1,\qquad A=V_{s_0/2}/2=2x^2-1.
$$
A square $V/2=y^2$ implies $y^2-2A^2=-1$. With $y>0$, write
$$
 y+A\sqrt2=(1+\sqrt2)^{2k+1},\qquad
 (1+\sqrt2)^k=u+w\sqrt2,\quad k\ge0.
$$
The parametrization follows by dividing by powers of $1+\sqrt2$ to reach $[1,1+\sqrt2)$, whose only unit of $\mathbb Z[\sqrt2]$ is 1, by taking the conjugate of absolute value at most one. We have $u^2-2w^2=(-1)^k$, $\gcd(u,w)=1$ and $A=u^2+2w^2+2uw$.

* For even $k$, $x^2=(A+1)/2=u(u+w)$. Thus $u$ is a square. The case $k=0$ gives $x=1$.
* For odd $k$, $x^2=w(u+2w)$. Thus $u+2w$ is a square. This is the rational coefficient of $(1+\sqrt2)^{k+1}$.

Both cases demand a positive even power whose rational coefficient equals a square $h^2>1$. This gives $h^4-2z^2=1$. Here $h$ is odd, and the consecutive coprime integers $(h^2-1)/2,(h^2+1)/2$ have product $z^2/2=2(z/2)^2$ with the first even. Thus the first equals twice a square, forcing $h^2-1$ to be a square, impossible.

Consequently, subject to the sign and transfer arguments, **every index from 13** works at $Q=1$ for all the following infinite families, $u\ge1$:
$$
 |P|=8u^2-2,\quad16u^2-2,\quad12u^2-2,\quad24u^2-2.
$$
The first two use $D=1$ and the last two $D=3$. Only the last two need the [new two-difference argument](q3.md). No computer-assisted proof of universal bases is required for these four conclusions.

## 6. Finite checks

[The audit checker](audit_transfer.py) ran the stronger odd test at $13\le m\le95$ for eligible Large and Middle pairs with $0<P,Q\le1000$. All 64,973 successful cases produced a witness by direct recurrence. Of these, 669 had a vanishing test with the extra doubling difference. There were 92 positive pairs across all three rows with $D=1$ or $3$, counting overlaps with previously known families. All passed direct checks at every index from 13 through 96. Combining the sign proofs at odd parts above 5 with the universal bases and these finite checks yields a draft conclusion from 13 for these 92 pairs and their sign reflections. There were also 7,485 direct checks of the small-odd-part calculations at even $P$ and $Q=1$. These counts concern the applications, not a verification of the number-field arguments.
