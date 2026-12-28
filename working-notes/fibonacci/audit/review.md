# Independent checks of the Fibonacci arguments

This review covers the odd, twice-odd, higher-power, witness and tripling notes in the audit edition, and the adjacent-level argument in Parts VII and VI. It uses the projective identities and cone calculation of Sections 3–5 of the Pell manuscript (PS). The review found **one false congruence, with a local repair**. It also found a shorter proof for the prime case. I found no counterexample to the proposed Fibonacci theorem after the repair. The tests below are diagnostics. The modular argument still uses classical results on the logarithmic transformation of eta and bounded denominators of congruence cusp forms, as cited in PS. I did not independently verify the cited editions of those sources.

## 1. A required correction to the local descent

In the original `higher.md`, in the step $m>t$, $3\mid t$, the assertion that $F_m$ is unchanged modulo eight on shifting by six is false. For $B=1,t=3,m=7$, the descent gives $m'=1$, while $F_7=13$ and $F_1=1$. In fact the residues at odd indices prime to three are $1,5,5,1$ at $1,5,7,11\bmod12$, so a shift by six swaps 1 and 5.

Use the following replacement for that step. As there, put $r=2^{a-1}$, $W_j=V_{rj}$ and $U_t=F_{rt}/F_r$. When $3\mid t$, coprimality gives $3\nmid mm'$. The odd denominators $W_m,W_{m'}$ are congruent modulo eight, because both are 3 modulo eight for $r=2$ and 7 for $r>2$. The odd denominators $F_m,F_{m'}$ are both 1 modulo four. Moreover $v_2(V_t)=2$ since $t$ is an odd multiple of three. Thus the 2-part of $V_t$ is a square and the 2-part of $U_t$ has unchanged character. Reciprocity on the remaining odd numerator parts has unchanged sign. Now use
$$
 W_{m'}\equiv W_m\pmod{U_t},\qquad F_{m'}\equiv F_m\pmod{V_t}.
$$
Both symbols are unchanged. The right side of (1) is $(-1/t)$ in both positions.

For $3\nmid t$ the sign computation in the original descent survives direct checking. In the four odd classes $1,5,7,11\bmod12$, $U_t$ is $1,-1,1,-1\bmod8$ and $V_t$ is $B,3B,-3B,-B\bmod8$. Thus $(-2/U_t)(2/V_t)=(2/B)(-1/t)$. In a decrease of $t$ to $|t-2m|$, the $U_t$ sign changes exactly when $t>2m$, and the only relevant minus-symbol is $(-1/o(W_m))$. This agrees with the claimed right side. The matrix nonvanishing argument uses the odd exponent $t$ in both symbols. For coefficients divisible by four the equality case of (3) has $W_m/2\equiv+1,-1$ at $U_{(m+1)/2}+U_{(m-1)/2}$ and $U_{(m+1)/2}-U_{(m-1)/2}$ respectively, the latter factor being 1 modulo four. Thus the paired denominator signs are constant in the test argument.

## 2. A shorter prime-power proof

The following argument replaces the signed modular obstruction in the **application** to higher powers. It uses only the local symbols and the elementary companion test of the odd note. No projective or modular argument at prime level is needed. All references to $B$ in this section use the already substituted coefficient $V_w(B)$.

Suppose $n=p>3$ and $L\in\{1,3\}$ is the factor of three in the original index. Write $P(t)$ for the Jacobi symbol of $F_{rLt}$ against the entire odd denominator product for $m=1,p$. For odd $t>0$, formula (2) of the higher note gives
$$
 P(t)=A(3/p)\,(-1)^{D(t)},\qquad
 D(t)=\begin{cases}
 0 & p\mid t,\\
 f_p(Lt)+f_p(2Lt+p)&p\nmid t.
 \end{cases}
$$
Here $A$ is independent of $t$. Indeed, the $m$-independent prefactors in (2) occur twice and $m=1$ always has reduced modulus 1. At $m=p$ the factor $(3/p)$ uses the original modulus even when the reduced modulus is 1. When $L=3$, the extra symbols at $o(V_{3rm})$ are constant by (3) applied to $V_3(B)$ after dividing the numerator by $F_{3r}$. All characters are nonzero by the matrix argument.

If the denominator product is a square, $P(t)=P(p)=1$. In the inherited-prime case $p\equiv1\bmod4$, and the rank is $2rL$. With $s=wrL$, the powers $\alpha^s,\beta^s$ of the ordinary Fibonacci roots modulo $p$ are opposite since $w$ is odd, and their product is 1. Hence $(\alpha^s)^2=-1$ and $F_{st}/F_s\equiv(-1)^{(t-1)/2}\bmod p$. The denominators $F_s,F_w$ are units there. This gives $P(t)=P(p)$ in this case too. Therefore
$$
 f_p(v)=f_p(2v+p)
$$
for all odd lifts of units $v$, since $Lt$ ranges over every residue modulo $p$ on odd lifts. The comparison requires no evaluation of $A$. If $A=1$ is separately proved, $(3/p)=-1$ already rules out an ordinary square at $t=p$.

Now a **single pair of arguments** contradicts this identity. Write $p=2^s u\pm1$ with $s\ge2$ and $u$ odd, and put $k=2^{s-1}$. The recurrence matrix to the power $2k$ is $-I$ modulo $V_k$ by Cayley–Hamilton, so $F_p\equiv-1\pmod{V_k}$ since the matrix and its inverse both have off-diagonal entries 1. As $F_p\equiv1\bmod4$ and $V_k\equiv3\bmod4$, reciprocity gives $(V_k/F_p)=-1$. On the other hand
$$
 F_{2k+p}/F_{k+p}\equiv V_k\pmod{F_p}
$$
because the shifts by $p$ multiply by the same unit and $(k,p)=1$. Taking $v=k+p$, an odd lift, gives
$$
 f_p(k+p)=f_p(2k+3p)=f_p(2k+p).
$$
The last equality is periodicity modulo $2p$. The two shifted Fibonacci numbers therefore have equal Jacobi signs by the odd-index formula, giving $(V_k/F_p)=+1$, a contradiction. This includes both 5 and 17. It also supplies the nonconstancy test for the twice-odd argument.

## 3. Elementary transitivity over squarefree moduli

For the composite case of the higher-power note, put $G=\left(\begin{smallmatrix}3&2\\3&3\end{smallmatrix}\right)$. The group generated by $G$ and the scalings $-1,2$ is transitive on the projective line over any squarefree $n$ prime to 6. The following proof avoids a subgroup classification.

At a prime $p\ge7$, the diagonal subgroup is cyclic of even order $d>5$. Otherwise $d$ would divide four, forcing $p\mid15$. Write $P$ for the generated group in $\mathrm{PGL}_2(\mathbb F_p)$. There is no common fixed point or invariant pair even over the algebraic closure. A diagonal generator and its square each have only the axes as fixed points, while $G$ moves both axes off the axes.

If $p\nmid|P|$, every nonidentity element has exactly two fixed points over the algebraic closure. A repeated eigenline without scalarity would give a projective unipotent of order $p$. Count fixed-point incidences. Over the finitely many orbits with nontrivial stabilizer orders $e_i$, the count gives
$$
 \sum_i(1-1/e_i)=2-2/|P|.
$$
There must be two or three such orbits, since every summand is at least $1/2$ and $|P|\ge6$. Two force both stabilizers to have order $|P|$. With three, the largest order is at least $d$, since a diagonal fixed point occurs. The other two must both equal 2, as $1/2+1/3+1/6=1$ and the sum of reciprocals must exceed one. The largest stabilizer then has order $|P|/2$, giving an invariant pair. Both possibilities contradict the preceding paragraph.

Thus $p\mid|P|$. By Cauchy's theorem there is a projective element of order $p$, which acts on the $p+1$ rational points by a $p$-cycle and one fixed point, since the action is faithful. A conjugate moves this point, proving transitivity. At $p=5$, doubling cycles all nonzero finite points and $G$ takes each axis into that set.

For composite $n$ take its largest prime $p$. Lift an order-$p$ element from the $p$-projection and raise the lift to
$$
 \prod_{\ell\mid n,\ \ell<p}\ell(\ell^2-1).
$$
This exponent is prime to $p$, because all smaller primes are odd and $\ell+1<p$. It kills the smaller coordinates and preserves order $p$ at $p$. Conjugation by any element of the full group keeps the smaller actions trivial. The subgroup fixing the smaller coordinates therefore acts transitively at $p$. First move the smaller coordinates by induction and then adjust $p$. The Chinese remainder theorem identifies this product of projective lines with the required projective line.

## 4. Arithmetic and witness checks in the original range

**Odd note.** The Jacobi argument includes the endpoint $i=m/3$ when $3\mid m$. At that endpoint the two floors sum to $a-1$, even for admissible $a$. In the rearranged sum, the surviving endpoint correction comes from having kept the first floor. For $3\nmid m$ the signs in converting the two interval counts to Dedekind sums can be reversed simultaneously since their combination is even. In the reduction at $g\mid n$, each prime of $F_{wg}$ is excluded from the numerator by the matrix expansion. Any remaining common prime with $F_{wd}$ would divide $F_{w(g,d)}$, impossible. The factor $F_{w(g,d)}$ disappears by even multiplicity for $g<n$. For $L=3$ use the same argument with $3w$ and the even-coefficient quotient character. The four projective pairs used to force vanishing stay primitive even when $t$ or $t-3$ is a nonunit, because the two last differences are $-2,-2t$ and $(t,t-3,n)=1$.

**Twice-odd note.** In the descent, $3\mid t$ gives a shift by $4t$, a multiple of twelve. Here preserving the odd Fibonacci residue modulo eight is valid, unlike the shift by $2t$ in the higher-power note. When $3\nmid t$, the three reciprocity changes after cancellation of the $\chi$ terms are $-\epsilon,-1,\epsilon$. Their product is 1. At the endpoint $m=1$ the symbol at denominator 1 equals 1 by convention. The proof at $4\mid B$ uses $V_{2t}(B)\equiv2\bmod16$, ensuring a trivial reciprocity correction. The shift by $m$ at odd $m$ multiplies the Fibonacci character by $(2/o(F_m))$ because a square root of $-1$ at an odd prime divisor of $F_m$ has character $(2/p)$ there. Multiplicities are included by the Jacobi product.

**Inherited prime.** At an odd prime $q\ne5$ the ratio of the two roots is defined and has order $N/q^{v_q(N)}$ if $q\mid C_N$. Indeed removing the $q$-part in the cyclotomic polynomial leaves a power of the separable cyclotomic polynomial of the remaining order. Frobenius sends the ratio to itself or its inverse. Every prime of the remaining order is smaller than $q$ since the order divides $q\pm1$ and both numbers are even. At 5 the specialization at 1 isolates the powers of 5. For $N=5^b$, $b\ge2$, the values of $C_N/5$ modulo 131 are 119 and 31 on the stated cycle, both nonsquares. The $N=3$ witness is 2. At $N=4$ the witness is 3. The two exceptional terms have $F_6=8$ and $F_{12}=144$.

In the mixed odd case put $g_0=n/q>1$. For $g=1,q$ the rank cannot divide $Lwg$ because a prime of $g_0$ still has its exponent reduced by one in $w$. Thus Frobenius applies to the quotients without division by zero. The tests force $H$ to vanish on units by comparison with $H(1)$. At $g_0$ the rank divides $Lwg_0$, so the quotient modulo $q$ instead has the character of $a$. The CRT conditions allow every nonzero class modulo $q$ here. Consequently $H$ is balanced on the $q-1$ positions with gcd $g_0$. In the four-term comparison the terms at $(C,B),(C,3B)$ together give
$$
 H(C/B)+H(2C/B)=\chi(2)
$$
because $B$ is a unit. The unit terms at $(1,t),(3,t)$ cancel. Thus $H(C)=\chi(2)$ at $q-3$ positions, more than $(q-1)/2$ since $q\ge11$. The two exclusions among nonzero residues of $C$ are $-3,-2$.

At twice an odd index, the trace character is unchanged by multiplying the test index by $q$. At higher powers the Fibonacci symbol may acquire a factor $(5/q)$ in the *residue*, but the character of this sign is 1 since $q\equiv1\bmod4$. This last congruence uses the paired valuation cancellation and the constant odd-part residues. When the odd part of the radical prime to 6 is $q$ alone, the rank calculation in Section 2 above supplies the missing comparison. The separate formulas at $2^a3^b$ work as stated. In particular, when $a=2,b>1$, $C_N/3\equiv-1\bmod3$ excludes three times a square.

## 5. Signed prime path, checked separately

The present sign in the **exact** identity is necessary. With nonzero $c,d,c+d$ the exact formula is
$$
 J(c,d)+J(d,c)=-J(c+d,c)-J(c+d,d).
$$
For example at $q=7,c=d=1$ the two sums before inserting the minus sign are $4,-4$. Each sum is even in the 2-local integers and hence equals its own negative modulo four.

For the oriented edge formula, if both numerators are odd, the triangle rule follows from this congruence. If $a$ is even and $b$ odd, the two subdivided contributions sum to $2J(c,c+d)-J(c,d)$ using the difference identity for $K(c+d,d)$. This equals $J(c,d)$ modulo four since the parities agree. The reversed case follows by skew symmetry. At $q\mid c$, the difference of the first two edge weights is $j_0$ for odd $a$ and $2cj_0\equiv2j_0$ for even $a$, exactly the third edge weight. Cyclic reorientation covers the other exceptional vertices. The denominator-reduction proof of path independence works for signed weights since immediate reversal cancels.

For an alternating-parity path, $b'_i=b_i/2$ or $2b_i$ at odd or even $a_i$ respectively. The prime cone calculation gives coefficient $-(q^2-1)/12=-2j_0$ at every interior $q\nmid c_i$. Moving the halving difference of these terms to the other side gives $j_0 b_i$ at odd $a_i$ and $2j_0 b_i$ at even $a_i$, modulo four. Summing first over all interiors, the even contributions telescope modulo four by $b_i c_i=c_{i-1}+c_{i+1}$ and $c_i$ odd. The odd contributions leave $-j_0(a_1+a_{k-1})$, since each double occurrence of an even numerator vanishes. This matches the two exceptional endpoints. Deleting the terms at interior $q\mid c_i$ adds their two incident exceptional edge weights. The total edge sum $A$ is even by counting ordinary mixed-parity edges, so $-12A/q\equiv4A\bmod16$.

Under division by three, the signed tripling hypothesis gives a correction $2j_0$ precisely on ordinary mixed-parity edges and exceptional odd-odd edges. The parity of this count is the sum of the parity of all mixed edges and of all exceptional incidences. Both are even by the endpoint conditions. This verifies the reduction to the four-$R$ congruence. The prime signed path therefore appears consistent, although the proof in Section 2 avoids requiring it for the Fibonacci application.

## 6. The two adjacent levels

I checked the extension with $L=3^bn$, $l=L/3$, $b\ge2$, $n>1$ squarefree prime to six. Here $H=j_{T,L}+j_{T,l}$, a different function from the one in Section 4.

**Local formulas.** At $m=3u$ the count for the multiplier 3 has one exceptional opposite pair represented by $u$. Multiplication by the unit $x$ transports the symmetric difference to the count $N_m(3/x)$ plus $[x\equiv-1\bmod3]$. This explains the extra term in the local note. It disappears upon subtracting consecutive levels. The residual constant is
$$
 Q_{9u}(1)-2Q_{3u}(1)+Q_u(1)=(9u^2-1)/(54u)\equiv0\pmod4
$$
because $u$ is odd. The $D$ difference at the two levels has weights in ratio $1/3\equiv-1\bmod4$, producing the same second difference of the $Q$ values. For the odd quotient test the two choices of the power of three cancel the common $F_h$ denominator even at $g=n$. This is essential when the inherited prime is the only prime of $n$. The character for twice an odd index follows from the odd trace polynomial at $V_3(B)$, dividing its leading factor by four. For the higher test the last trace in $F_{rh}$ contributes $-1$ exactly for $r>2$. The corrected descent from Section 1 is sufficient.

**Passage to the projective line.** For $m=3^k n$, each difference numerator has even parity on the divisor cube. If $n=p$ is prime the surviving mixed term of $j_D+j_T$ is
$$
 \ell(p)[3^k\nmid cd]+e(p)[p\nmid cd].
$$
It cancels between levels on pairs of 3-units. For general $n$, grouping lifts above a fixed residue modulo $v/(AB)$ is valid even if that modulus shares factors with $A$ or $B$, since the lift variable ranges independently modulo the coprime $A,B$. In affine reduction, swapping $B$ for $b_0/B$ changes the Möbius sign by $\mu(b_0)$ and leaves the reduced ratio unchanged. All powers of three lie outside $a_0 b_0$, so one unit lift works at both levels.

**Propagation.** Doubling invariance on 3-unit affine inputs implies symmetry of $H(c,d)$ whenever both entries are 3-units, using affine reduction. At $(t+1,t)$ with $t\equiv1\bmod3$ the four terms therefore reduce to $H(t+1)=H(t)$. On this same class the maps $A(t)=-t-1$ and $B(t)=-2t$ are bijections preserving $H$. Their composition $BAB^{-1}A$ is translation by 3, transitive on that class modulo $L$. Since $H(1)=0$, negation and affine reduction give vanishing on all pairs of 3-units. At $3\mid c$ the four terms at $(c+d,d)$ now give $H(c,d+c)=H(c,d)$. The reversed orientation satisfies $H(d,c)=H(2c,d)$, so iteration of the shift by $2c$ exactly $(L+1)/2$ times gives the shift by $c$.

**Path and modular unit.** At a denominator divisible by three the contributions on adjacent edges use the same orientation relative to that vertex after subdividing odd-odd edges. The neighboring denominators agree up to sign and a multiple of the central denominator, so these terms cancel. Each correction indicator for a prime power $p^k$ has even sum because consecutive denominators are coprime, both outer denominators are divisible by the prime power and the edge count is even. For $s=m/(c,m)$, the Bernoulli sum over the units modulo $s$ is $\prod_{p\mid s}(1-p)/(6s)$. Multiplicity $\varphi(m)/\varphi(s)$ gives exactly $h_m(c)$ in the draft. If $8\nmid\varphi(m)$ the two primes are both 3 modulo four and $\mu(\operatorname{rad}s)\operatorname{rad}s/s^2\equiv1\bmod4$. Thus all interior coefficients disappear modulo four. Each $R$ difference is divisible by eight separately, so changing its odd multiplier or sign does not affect its value modulo sixteen.

The Fourier argument works after the integral $P(X)$ power is removed from $W$. Removing this factor preserves bounded denominators by formal multiplication with an integral power series of constant term one. No modularity of that modified series is needed. The remaining series before the exponent $3/2$ is taken has first nonconstant coefficient $-\mu(3n)$ in $Y=X^{3^{b-2}}$, including $b=2$. The lowest valuation at degree $j$ of the square root of its cube is uniquely achieved by the $j$th binomial term. The resulting valuation $-j-v_2(j!)$ contradicts the bounded-denominator consequence of modularity stated in PS.

**Rank twist.** The rank contains $3^b$, so $q$ divides neither $F_{wg}$ nor $F_{wqg}$ for the odd quotient comparison. Every reduced modulus in the pair of divisors $d,qd$ of $n$ at input $qt$ divides $L/q$. Multiplication by $q$ is therefore a sign modulo each such odd modulus and also modulo twice that modulus. This proves $H(qt)=0$ even if $n=q$. In the odd case the comparison with $qg$ is needed only if $q\nmid g$. The CRT choices in that comparison remain possible because the required residue of the quotient index is a unit modulo $L/g$. At higher powers of two all the odd parts of the trace denominators are 1 modulo four, implying $q\equiv1\bmod4$ if a twist survives. This makes the Frobenius sign immaterial. These arguments give the doubling hypothesis at all required inputs.

## 7. Independent finite diagnostics

Run the following commands in the checks directory with Python 3.9 or newer and assertions enabled.

~~~sh
python3 prime.py
python3 paths.py
~~~

The checks use only the Python standard library. In `prime.py` all 3,640 sampled descent steps violated the original modulo-eight assertion and satisfied the corrected local identity. It also checked 18,990 prime comparisons including 414 nonunit baselines, 562 explicit prime witnesses, and 24 inherited-rank comparisons. In `paths.py` the Dedekind sums come from exact reciprocity, with a direct sawtooth cross-check for the $D$ bits. Ordinary continued fractions provide paths with alternating determinant signs. The script checked 4,080 prime paths and 66,910 signed insertions, 6,621 Bernoulli terms and 12,298 direct $D$ comparisons with correction and four-term checks. Across 16 pairs of levels it reduced 1,600 path sums to pairs of 3-units by telescoping, including 3,247 interior contributions. Of these path sums, 539 were nonzero. This last test checks the reduction identity without assuming the false vanishing hypothesis.
