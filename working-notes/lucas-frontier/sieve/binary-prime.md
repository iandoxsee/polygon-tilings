# Removing the coefficient bound at a power of two times a prime

**Proof draft for independent review.** Let $P,Q$ be nonzero coprime integers with $Q\equiv2\pmod4$, and let $U_0=0, U_1=1, U_{j+2}=P U_{j+1}-Q U_j$. A witness at $n$ is a prime away from $P^2-4Q$ dividing $U_n$ to odd order and no earlier positive term. For **either sign of the discriminant**, there is a witness at
$$
 n=Bp,\qquad B=2^b\ge8,\qquad p\text{ an odd prime}.
$$

For real roots [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) already covers every index above six for these coefficients.

For complex roots this closes the remaining single odd prime to exponent one in the [two-exponent bound](mixed-binary.md) for this coefficient class. Combined with [squarefree indices](squarefree-complete.md), [prime powers](digits.md), [four times a prime](four-prime.md) and [two repeated factors](half-step.md), it gives a witness at **every index above 30 with at most one distinct odd prime factor** for complex roots and $Q\equiv2\pmod4$.

**Idea.** At a failure, sampling every second term leaves at most three sign patterns. The only difficult one is an exact quarter of the circle. Unless $p\equiv1\pmod B$, project that quarter to the circle of length $B$ and a single quadratic character forces $p\equiv3,5\pmod8$ at large $B$. A short shift excludes both. In the remaining class $p=1+Bh$ the prime $p$ could itself divide the cyclotomic factor. Use a multiplier that is 1 modulo $B$ and a power of two modulo $p$, chosen from the valuation of $h$. This makes the inverse land in the middle half while the actual count is even. Just one valuation calls for two multipliers.

![At B=8 and p=17 two multipliers have equal counts on the quarter and opposite reference bits.](binary-prime.svg)

## 1. The sign tests at the original conductor

Let $\alpha,\beta$ be the roots of $X^2-PX+Q$. Write $N=Bp$, $z=\exp(2\pi i/N)$, $\xi=z+z^{-1}$, $K=\mathbb Q(\xi)$ and
$$
 A=P^2-2Q-Q\xi,\qquad R=(2-z)(2-z^{-1}).
$$
All parity calculations are modulo two. The root ratio has infinite order because otherwise $P^2/Q$ would be an integer. Under failure the norm $C_N=\Phi_N(\alpha,\beta)$ of $A$ is odd and has even valuations except possibly at $p$. Indeed, at an odd prime dividing it the reduced ratio has order $N$ off $p$ and order $B$ at $p$. In the former case that prime is outside the discriminant, first occurs at $N$, and has the same valuation in $C_N$ and $U_N$. In the latter case $B\mid p-1$ or $B\mid p+1$. Valuations pass unchanged from $C_N$ to $A$ since $A=0$ prescribes the residue of the integral generator $\xi$ uniquely in the prime field. These are the arguments of [comparison, §1](comparison.md), with 2 excluded by parity.

Let $S$ be the set of unit positions $1\le j<N/2$ where the conjugate $A_j$ is negative. For odd $r$ coprime to $N$ put
$$
 F_S(r)=\sum_{j\in S}\left\lfloor rj/N\right\rfloor,\quad
 H_v(r)=[2(r^{-1}\bmod v)>v],\quad
 D(r)=H_N(r)+H_{N/2}(r)+H_B(r)+H_{B/2}(r).
$$
Under failure
$$
 F_S(r)=D(r)\tag{1}
$$
for all positive such $r$ if $v_p(C_N)$ is even, and at least for $r\equiv1\pmod{2B}$ otherwise. Indeed use the unit $E_r(z)=z^{(1-r)/2}(1-z^r)/(1-z)$ against $A/R$ in quadratic Hilbert reciprocity. Both $A,R$ are dyadic units congruent modulo four, so the dyadic symbols are trivial. At $p$ the reduced $z$ has order $B$, making $E_r=1$ there for these restricted tests. As in [comparison, §§2–3](comparison.md), the reference contributes the Jacobi bit of $2^{(1-r)/2}(2^r-1)$ over $\Phi_N(2)$. The four Mersenne terms have exponents at least four, so the power of two contributes nothing and the [Lenstra–Granville inverse formula](seven.md#an-existing-inverse-formula) gives $D$. Since $R$ is totally positive, the real contribution is exactly $F_S$.

For $p=3,5$ and $B=8,16,32$, $B>p+1$ excludes $p$ in the norm. [Proof table 1](audit_binary_prime.py) tries every cutoff $0\le k<N/2$ in (1), using $S=\{j\le k:(j,N)=1\}$ and every positive odd unit $r<N$. None survives at $40,48,80,96,160$. At 24 the cutoffs 5 and 6 survive. A separate elementary argument handles that index.

**Index 24.** Write $V_j=\alpha^j+\beta^j$. We have
$$
 V_4=P^4-4P^2Q+2Q^2\equiv1\pmod{16},\qquad
 C_{24}=V_4^2-3Q^4\equiv1\pmod8.
$$
The first congruence uses $P$ odd and $Q\equiv2\pmod4$. There is no possible old prime, so failure would give $C_{24}=Y^2$ for odd $Y$, the negative sign excluded modulo eight. The factors $(V_4+Y)/2$ and $(V_4-Y)/2$ have opposite parity and product $12(Q/2)^4$. They are coprime since a common odd prime divides $V_4$, which is coprime to $Q$, and if $3\nmid Q$ then 3 occurs just once in the product. Up to order and a common sign the factors are either $4a^4,3b^4$ or $12a^4,b^4$ for positive odd $a,b$. Their sum $V_4$ is therefore $\pm7$ or $\pm13$ modulo sixteen, impossible.

## 2. Why just one pattern remains

For real roots $S$ is empty, including when $Q<0$. Otherwise put $x=\arccos(|P|/(2\sqrt Q))/\pi$. Then $S$ is the prefix $j<Nx$. Sample at stride two. The parameters become $P^2-2Q,Q^2$ with $4\mid Q^2$, and the angle fraction becomes $y=\min(2x,1-2x)$. Failure persists at $M=N/2$. A sampled witness avoids the sampled discriminant $P^2(P^2-4Q)$ and thus $P$. Its original rank $d$ satisfies $d/\gcd(d,2)=M$, giving $d=N$ since $M$ is even, with unchanged valuation.

By [the exact prefix result, §§2–5](mixed-binary.md#2-what-doubling-leaves-undecided), the unit prefix through $My$ at conductor $M$ is empty or full. That input applies for $p\ge7$ or $B/2\ge32$ here. Since $Nx$ equals $My$ or $M-My$ and reflection preserves units, $S$ is empty, full, or the exact quarter $j<N/4$. Its size is even in all three cases, the quarter having $B(p-1)/8$ positions. Thus adding a multiple of $N$ to a test preserves both bits, and we may use any signed test $r\equiv1\pmod B$ by lifting it to a positive representative 1 modulo $2B$.

Empty and full are impossible. Choose $r^{-1}\bmod N=1+Bu$ in $(N/4,3N/4)$, using $u=(p-1)/2$ or $(p+1)/2$. At most one of these two candidates $1+Bu$ is divisible by $p$. Then $D(r)=1$, since $H_v+H_{v/2}$ detects the open middle half of the inverse residue modulo $v$. For the positive lift of $r$ equal to 1 modulo $2B$ the unit $E_r$ reduces to 1 above $p$ at every conjugate. Its norm $\pm1$ is therefore $+1$, so even the full sign sum is zero.

Henceforth $S$ is the quarter and $F=F_S$. In particular $C_N>0$. Also
$$
 C_N=V_{Bp/2}/V_{B/2}\equiv1\pmod8
$$
by $V_{2u}=V_u^2-2Q^u$ with $u\ge2$ and $V_u=\alpha^u+\beta^u$ odd. So an odd valuation at $p$ requires $p\equiv1\pmod8$, hence $p\equiv1\pmod B$ by the order condition.

## 3. When $p$ is not 1 modulo $B$

All valuations are even. Suppose first $B\ge64$. Write $w=z^p$ and take the relative norm $A_0$ of $A$ to the real field of conductor $B$. Its valuations are even, and modulo four it is the relative norm of $R$, namely
$$
 A_0\equiv\frac{(2^p-w)(2^p-w^{-1})}{(2-w^{1/p})(2-w^{-1/p})}
 \equiv\frac1{R(w^{1/p})}\pmod4,
$$
where $R(v)=(2-v)(2-v^{-1})$ and $1/p$ is taken modulo $B$. The fraction comes from taking all $p$ lifts of $w$ and removing the unique lift of order $B$. The denominator is a dyadic unit. Use $w^{1/p}$ as generator and apply reciprocity as in §1 to $A_0 R(w^{1/p})$ against $E_s(w^{1/p})$ with $s=1+B/2$. The finite contribution is $H_B(s)+H_{B/2}(s)=1$ since the reference has norm $\Phi_B(2)$.

Let $C(j)=[\min(j\bmod B,-j\bmod B)<B/4]$ on odd residues. In these coordinates the sign bit of $A_0$ is $Y(j)=C(pj)+C(j)$. Indeed, count the positions of the original quarter reducing to $\pm pj$ modulo $B$. Full periods count twice, and either remaining length $B/4$ or $3B/4$ contributes $C(pj)$ modulo two. The multiples of $p$ removed contribute $C(j)$. Thus $Y$ is invariant under $j\mapsto B/2-j$. On each such pair the signs of $E_s$ sum to one since
$$
 \lfloor sj/B\rfloor+\lfloor s(B/2-j)/B\rfloor
 \equiv(s-1)/2+\lfloor 2sj/B\rfloor\equiv1
$$
for $0<j<B/4$ odd. Hence the real contribution is the number of odd $j<B/4$ with $C(pj)=0$, modulo two. This is the sign bit of the conjugate by $p$ of
$$
 \prod_{0<j<B/4,\ j\ {\rm odd}} 2\cos(2\pi j/B)=\sqrt2
$$
by squaring and evaluating $\Phi_{B/2}(-1)=2$. Reciprocity forces the conjugate negative, giving $p\equiv3,5\pmod8$.

Now choose $r=1+N/8$. Its inverse is $1-N/8$ since $64\mid N$. Thus $D=1$ from the middle-half test at $B$ and the outer position at $N$. But
$$
 \lfloor rj/N\rfloor=\lfloor j/8\rfloor+[j\equiv7\pmod8,\ j>N/8]
$$
on the quarter. The first term sums to zero on all odds and separately on the multiples $j=pu$, since blocks of length 16 have even weight in either case. The second term counts $N/64$ before removing multiples and $B/64$ among the removed multiples. The net parity is zero, a contradiction.

**Small $B$.** For $B=8,16,32$ we have already handled $p=3,5$. Use $r=t+ap$ for $1\le t\le3$, $0\le a<B$, $t+a$ odd. Both bits depend only on $p\bmod 12B$ for positive odd $p\ge5$ coprime to 3. This statement uses the set of odd $j<N/4$ excluding multiples of $p$ even for composite representatives.

Indeed the inverse modulo $N$ is $(1+kp)/t$ with $0\le k<Bt$ determined by $1+kp\equiv t(r^{-1}\bmod B)\pmod{Bt}$. Middle-half membership depends on $k$, since $1/p$ cannot shift $k$ across either integer boundary $Bt/4,3Bt/4$. For the floors write $j=Bi+u$ with $0<u<B$ odd. The baseline $ai+\lfloor au/B\rfloor$ gains $3B$ successive terms when $p$ increases by $12B$, of even total. There is at most one extra crossing, at $j/N\ge c/t$ where $c=1-\{au/B\}$. If $c/t<1/4$, the count increases by $3B-12Bc/t$, even since $Bc$ is an integer. Otherwise there are none. Removed positions $j=pu$ with $u<B/4$ have floors $\lfloor ru/B\rfloor$ of unchanged parity. [Proof table 2](audit_binary_prime.py) finds no surviving class among the 24, 56 and 120 classes respectively with $p\not\equiv1\pmod B$.

## 4. When the old prime could occur

Let $p=1+Bh$ and write $h=2^d m$ with $m$ odd. The following argument uses only the quarter and (1) for $r\equiv1\pmod B$. Set
$$
 t=2^{d+1},\qquad r=t-(t-1)p.
$$
Modulo $p$ this is $t$. Its inverse modulo $N$ is $p-(p-1)/t+pB/2$, by reduction at $p$ and $B$. This puts it in the middle half, so $D(r)=1$.

Write $K_0=Bh/4$. To compute $F$, first include all odd $j<N/4$. They have the form $j=Bk+u$ with $u$ odd in $(0,B)$, $0\le k<K_0$, plus $k=K_0$ for $u<B/4$. Then subtract the multiples $j=pw$ for odd $0<w<B/4$.

**Odd $h$.** Here $t=2$. Each term is
$$
 -k-1+[k\ge(hu+1)/2],
$$
by taking the ceiling of $hu/2-u/(2B)$. The baseline cancels on full blocks and contributes $B/8$ on the extra quarter. The crossing term occurs only for $u<B/2$ and has total
$$
 (B/4)K_0 - \sum_{u<B/2,\ u\ {\rm odd}}(hu+1)/2 + B/8
 = (B/4)K_0-hB^2/32,
$$
even. The multiples of $p$ each contribute $-hw$, cancelling the baseline. Thus $F=0$ against $D=1$.

**The common count for $4\mid t$.** Here $h$ is even. To include an extra test later, allow $r=t-Cp$ with $C=t-1$ or $t+1$. Write $L=Cu\bmod B$. The summand is
$$
 -Ck-\lfloor Cu/B\rfloor-1+
 \sum_{v=0}^{t/4-1}[k\ge T_{u,v}],\qquad
 T_{u,v}=\frac{h(Bv+L)}t+\frac{Bv+L-tu}{tB}.\tag{2}
$$
This follows by counting the integers crossed as $tj/N$ increases from zero to $t/4$. Here $-1<T_{u,v}<K_0+1$ and $K_0$ is even. In each full range of $k$ the baseline cancels after summing over $u$. The number of crossings for fixed $u,v$ is $K_0-\lceil T_{u,v}\rceil$ **if the ceiling lies in** $[0,K_0]$. For the tests below this always holds since $h(Bv+L)/t\le K_0-h/t$, the correction is strictly below $1/4$, and $h/t\ge1/4$. At the extra positions $k=K_0$ every crossing occurs. Thus the all-odd count has parity
$$
 \sum_{u<B/4}(\lfloor Cu/B\rfloor+1+t/4)+\sum_{u<B}\sum_v\lceil T_{u,v}\rceil,\tag{3}
$$
where $u$ is always positive and odd. The multiples to subtract have parity zero for $C=t-1$ and $B/8$ for $C=t+1$ since $h$ is even and $r=\pm1-CBh$.

**When $4\mid h$.** Here $t\ge8$, $C=t-1$, and $h/t=m/2$. The first term of $T_{u,v}$ is a half-integer, and its ceilings sum to zero modulo two since $t/4$ is even and $mB/2$ even. The correction lowers the ceiling by one precisely for
$$
 Bv+L<t(u-B/2).
$$
This needs $u=B/2+w$ with $w$ odd in $(0,B/2)$. The number of such $v$ is
$$
 \min(t/4,\lfloor Cw/B+1/2\rfloor).
$$
Indeed $\lceil (tw-L)/B\rceil=\lfloor Cw/B+1/2\rfloor$ by $L\equiv Cw+B/2\pmod B$. For $w<B/4$ the uncapped count is at most $t/4$. For $w>B/4$ it is at least $t/4$. Substitution into (3) gives
$$
 F(r)= B/8+\sum_{u<B/4}[Cu\bmod B>B/2]=0.
$$
For $B=8$ the single bit is one. For $B\ge16$ the sum is the sign bit of the conjugate by $C$ of $\prod_{u<B/4}2\sin(2\pi u/B)=\sqrt2$. The product identity follows by squaring and using $\Phi_{B/2}(1)=2$. The factors of $i$ in the sine formula contribute no sign since their number is even. The conjugate is positive since $C\equiv-1\pmod8$. This contradicts (1).

## 5. The exceptional valuation needs two tests

If $h=2m$ with $m$ odd, abandon $t=4$ and take $t=8$ in (2)–(3) with $C=7,9$. Negate the latter test to ensure $r\equiv1\pmod B$. This preserves both bits since $|S|$ is even and middle-half membership is unchanged by negation. The inverse residues of $8-7p$ and $-8+9p$, divided by $N$, are respectively
$$
 \frac m4 + \frac{p-(p-1)/8}{Bp},\qquad
 -\frac m4 + \frac{1+(p-1)/(8p)}B\pmod1.
$$
Indeed the residues are 1 modulo $B$ and inverses of $\pm8$ modulo $p$. The two small positive offsets are below $1/4$. Exactly one of the resulting residues lies in the middle half, so the two $D$ bits differ.

The $F$ bits agree. To see this, the ceilings of the leading terms $m(Bv+L)/4$ cancel between the two sums by permutation of odd $L$. Their fractional parts are $a/4$ where $a=mCu\bmod4\in\{1,3\}$. The correction lowers a ceiling by one just for $Bv+L<8u-2aB$. There are two positions $v=0,1$, so the change is odd exactly when $\lceil (8u-L)/B\rceil=2a+1$. The left side is $\lfloor9u/B\rfloor$ for $C=9$, and $\lfloor7u/B\rfloor+1$ for $C=7$.

On $mu\equiv1\pmod4$ the respective target floors are therefore 3 and 6. On the other odds the targets are 7 and 2. Replacing $u$ by $B-u$ on this other class gives targets 1 and 4 on the first. By (3) and the multiples of $p$, the sum of the two bits is
$$
 \frac B8+\sum_{u<B/4}(\lfloor7u/B\rfloor+\lfloor9u/B\rfloor)
 +\sum_{\substack{u<B\\ u\equiv m\bmod4}}
 \big([\lfloor9u/B\rfloor\in\{1,3\}]+[\lfloor7u/B\rfloor\in\{4,6\}]\big).
$$
It vanishes for $m\equiv1,3\pmod4$ and $B=8,16,32,64,128,256$ by [proof table 3](audit_binary_prime.py). These suffice. The expression is periodic modulo two under $B\mapsto B+504$ for positive multiples of eight coprime to 63. Each endpoint with denominator 7 or 9 shifts by a multiple of eight. In the first sum the endpoint $B/4$ occurs three times by counting the crossings at $B/7,B/9,2B/9$. Its shift by 126 adds odd parity three times, cancelling the change in $B/8$. Finally the powers of two from eight onward repeat modulo $504=8\cdot63$ after six doublings. This proves the equality, contradicting (1).

## Example and checks

For $(P,Q)=(1,6)$ the exact exceptions on the union of the squarefree indices and the indices with at most one distinct odd prime factor are **1, 2 and 8**. The first two terms are 1. At 8 we have $U_8=-539=-11\cdot7^2$ with $11\mid U_4$. For the finite check through 30 remove all factors shared with 23 or earlier terms from $|U_n|$ by repeated gcd. Exactly these three indices leave a square. For this particular sequence the earlier [two-exponent bound](mixed-binary.md) and a longer finite check would also suffice. The improvement here is independence of $P,Q$ within the stated class.

Run `python3 -B audit_binary_prime.py` using Python 3.10 or later. The first three tables are finite parts of the proof. The remaining tests check formulas directly on samples, including composite representatives where only the floor identities matter. The argument depends on the cited prefix draft. It is a paper proof with finite Python checks, without an end-to-end Lean verification. Neither arbitrary odd supports nor the remaining coefficient classes of [Granville, §7](https://arxiv.org/abs/1212.6306) follow. We make no claim of priority. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checking and exposition.
