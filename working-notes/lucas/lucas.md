---
title: "Odd multiplicities in a two-parameter family of Lucas sequences"
author: "Ian Doxsee"
subtitle: "Working notes for review · Extensive assistance from Astra 6.3"
geometry: margin=0.91in
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. Proposed extension

For $P>0$ odd and $C\equiv1\bmod4$ of either sign, assume $(P,C)=1$ and $D=P^2+4C>0$. Define
$$
 U_0=0,\quad U_1=1,\quad U_{j+2}=P U_{j+1}+ C U_j,\qquad
 V_0=2,\quad V_1=P,\quad V_{j+2}=P V_{j+1}+C V_j .
$$
In the convention $U(P,Q)$ with a minus sign in the recurrence, $Q=-C$. The roots $\alpha,\beta$ of $X^2-PX-C$ have $\alpha>|\beta|$ and all positive-index terms are positive. Put $A_N=\prod_{d\mid N} U_{N/d}^{\mu(d)}$ where $\mu$ is the Möbius function. A prime is **new** if it divides no earlier positive-index term of $U$.

**Proposed theorem, subject to the Fibonacci draft's inputs.** For $N>2$ the term $U_N$ has a new prime of odd multiplicity except possibly at 6 and 12. At those indices remove all factors of 2 and 3 from $P^2+3C$ and $P^4+4CP^2+C^2$, respectively. A witness exists exactly when the resulting integer is nonsquare.

In particular **the proposed threshold 13 works throughout this two-parameter family**. It is sharp for the family since $U_{12}(1,1)=144$. Examples beyond the Fibonacci recurrence include $(P,C)=(3,1),(1,5),(5,-3)$. Section 7 gives a separate proof for powers of five that also covers other congruence classes. We count discriminant primes at their first appearance. For the stricter primitive convention, see Section 8.

This is a conditional research draft in the sense that it relies on specific lemmas of the accompanying [Fibonacci draft](https://github.com/iandoxsee/polygon-tilings/tree/7bee7402aa481503d3f631f87daae1ae934a1b59/working-notes/fibonacci), denoted F, and its background PS. Specifically, we use the odd Jacobi floor formula (F II §1), the even symbol formulas (F III, IV and VI), and the projective and modular obstructions in F I, II, IV and VII. Section 7 below is independent of these inputs. Those proofs still require independent review. We use neither the all-index Fibonacci conclusion nor a computational certificate as a premise. For context see [Granville §7](https://doi.org/10.4064/aa155-4-7) and [Alecci, Miska, Murru and Romeo, Theorem 14](https://arxiv.org/abs/2308.10216). We make no priority claim. Astra 6.3 was used extensively for the underlying work. ChatGPT and Codex assisted with this extension, checking and writing.

**Consequences.** For the companion sequence $V_n$, a prime new among positive-index terms to odd multiplicity exists for all $n\ge7$. Indeed a prime new at $U_{2n}$ divides $V_n=U_{2n}/U_n$ with the same valuation and divides no earlier $V_i$. For the ordinary Lucas numbers this threshold is sharp since $V_6=18$ has only old primes. Section 8 gives product consequences.

## Why the question gets harder

A nonsquare $A_N$ need not yield a new prime to odd exponent. For example $U_{12}(5,1)$ has $A_{12}=726=6\cdot11^2$. Both 2 and 3 appeared earlier. Our method compares quadratic characters for the new recurrence with those at the **same $P$ and $C=1$**. Some individual signs change. We compute those changes and show exactly where they disappear in products.

For $N>1$ the homogeneous cyclotomic polynomial gives $A_N=\Phi_N(\alpha,\beta)$ by Möbius inversion. This is a positive integer, and $U_N=\prod_{m\mid N}A_m$. At a new prime $q$ the valuations in $U_N$ and $A_N$ agree. A prime dividing $C$ never divides $U_N$ since $U_N\equiv P^{N-1}\bmod |C|$.

For odd $q\nmid CD$ dividing $A_N$, the rank (first index of divisibility) is the order of $\alpha/\beta$ modulo $q$ in the splitting field. Writing $N=rq^e$, $q\nmid r$, this order is $r$, since reduction gives $\Phi_N(X)=\Phi_r(X)^{\varphi(q^e)}$ and $X^r-1$ is separable. Frobenius gives $r\mid q\pm1$. Thus an old odd prime can only be the largest prime factor of $N$. At odd $q\mid D$ the roots coalesce, $U_i\equiv i(P/2)^{i-1}\bmod q$, and $\Phi_N(1)$ shows $q\mid A_N$ only when $N$ is a power of $q$. Its rank is $q$.

# 2. Transport of three local characters

Write $o(x)$ for the odd part of a positive integer. Parentheses $(x/y)$ in a character denote a Jacobi symbol with odd positive denominator. A superscript $0$ denotes the comparison sequence at $(P,1)$. Write $\delta=[3\mid m]$, using brackets for indicators, and set
$$
 z=(2/|C|),\qquad E=(C/P),\qquad c=v_2(V_3),\qquad
 A=(-1/o(V_3))(-1/o(V^0_3)),\quad Z=(2/o(V_3))(2/o(V^0_3)).
$$
Symbols with denominator 1 are 1. The ratio of two signs is their product. The following formulas concern positive odd $m$, with $g=(m,t)$.

**Odd.** For odd positive $t$ coprime to $m$, the ratio of $(U_t/o(U_m))$ to the corresponding sign at $C=1$ is
$$
 z^{[3\mid m][t\equiv-1\bmod3]}. \tag{1}
$$

**Twice.** For $t\ge0$, the ratio for $(V_{2t}/o(V_m))$ is
$$
 E^t z^{c t\delta}
 \begin{cases}
 z^{[g\equiv-1\bmod3]} A^\delta & 3\nmid g,\\
 Z z^{(g/3-1)/2} & 3\mid g .
 \end{cases} \tag{2}
$$

**Higher.** For odd positive $t$ and $r=2^k$, $k\ge1$, the ratio for $(U_{rt}/o(V_{rm}))$ is
$$
 (E z^{[3\mid g]})^{[r=2]}. \tag{3}
$$

## Preliminary facts

The matrix $M=\left(\begin{smallmatrix}P&C\\1&0\end{smallmatrix}\right)$ satisfies $M^j=U_jM+C U_{j-1}I$, and has trace $V_j$ at power $j$. At modulus $U_j$ its $j$th power is scalar with square $(-C)^j I$. At modulus $V_j$ its $2j$th power is $-(-C)^j I$. All moduli here are prime to $C$. Euclidean reduction gives $(U_i,U_j)=U_{(i,j)}$. No odd prime divides both terms of either mixed pair in (2) or (3). For (2) compare $M^{4tm}$ via $V_{2t}$ and $V_m$ to get opposite signs, and for (3) compare $M^{2rtm}$ via $U_{rt}$ and $V_{rm}$. This also covers repeated prime factors since only nonvanishing is needed.

For any positive integer $x$ prime to $C$, reciprocity gives
$$
 (C/o(x))=(x/|C|)z^{v_2(x)} .
$$
This includes negative $C$ because $C\equiv1\bmod4$. For $x=U_i,V_i$ the first factor is $E^{i-1},E^i$ respectively, by reduction modulo $|C|$.

Parity has period three. For odd $j$ divisible by three, $v_2(U_j)=1$ and $v_2(V_j)=c\ge2$. Indeed $U_3=P^2+C$, $V_3=P(P^2+3C)$. For odd $h$, factorization at $3h$ gives $U_{3h}/U_3=U_h(V_3,C^3)\equiv1\bmod4$ and
$$
 o(V_{3h})\equiv h C^{3(h-1)/2}o(V_3)\pmod8.
$$
The latter follows from the linear term of the odd trace polynomial, since $16\mid V_3^2$. For $3\nmid j$ odd, $U_j\equiv1\bmod4$, and the ratio of $(2/U_j)$ to its comparison value is $z^{[j\equiv-1\bmod3]}$, as is the ratio for $(2/V_j)$. To check these statements use $M^{12}\equiv I\bmod8$ by squaring $M^3\equiv I\bmod2$ twice. At $j=1,5,7,11$, $U_j$ has residues $1,5,5,1$ if $C\equiv1\bmod8$, and $1,1,5,5$ if $C\equiv5\bmod8$. The residues of $V_j/P$ in these cases are $1,3,5,7$ and $1,7,5,3$, respectively.

For any $i>0$, $V_{2i}=V_i^2-2(-C)^i$. For $3\nmid i$ it is $3\bmod8$ at odd $i$ and $7\bmod8$ at even $i$. For $3\mid i$ it has valuation one, with odd part $C\bmod8$ at odd $i$ and $1\bmod8$ at even $i$. This follows by doubling from odd $i$. In particular the odd parts in this last case are $1\bmod4$.


# 3. Proofs of the transport formulas

## Odd indices

Adding $2m$ to $t$ multiplies the numerator of (1) modulo $U_m$ by $(-C)^m$. Its character is 1 because $(-1/o(U_m))=z^\delta=(C/o(U_m))$. Reflection of the odd index contributes $z^\delta$, since $U_{-t}=C^{-t}U_t$. Both changes match (1). On interchanging $m,t$, at most one index is divisible by three. Thus the reciprocity sign on the odd parts is 1. Restoring powers of two yields exactly the change on the right of (1) by the table in Section 2. Descent by signed division by twice the smaller odd index proves (1), with base denominator 1.

For later use, a trace coefficient divisible by four in place of $P$ and a second coefficient $1\bmod4$ give character 1 at coprime odd arguments. The corresponding odd-index terms are $1\bmod4$, and the second coefficient has trivial character against them by reciprocity, since they reduce to even powers of the trace coefficient. The same descent applies.

## Twice odd indices

In (2) adding $m$ to $t$ multiplies the numerator modulo $V_m$ by $C^m$, giving sign $E z^{c\delta}$. Reflection of $t$ has no effect by the even exponent. The formula has those same transformations. Reduce to $0\le t<m/2$. At zero the character is $(2/o(V_m))$, with comparison ratio as displayed in (2) by the preliminary facts.

For $0<t<m/2$ set $m'=|m-4t|$, $\epsilon=\operatorname{sgn}(m-4t)$ and $L=V_{2t}$. Modulo $o(L)$, the change from $V_m$ to $V_{m'}$ multiplies by $-C^{-2t}$ if $\epsilon=1$, and by $C^{m'-2t}$ otherwise, using $V_{-j}=(-C)^{-j}V_j$. Here and below negative powers are taken only at invertible residues.

If $3\nmid t$, $L$ is odd and $3\bmod4$. Also $(C/L)=1$. In the ratio between recurrences, the change of $(V_m/L)$ is therefore trivial. Removing the powers of two from $V_m,V_{m'}$ gives the extra comparison factor $z^{ct(\delta+\delta')}$, with $\delta'=[3\mid m']$. Indeed $(2/L)=(-1)^t$, $c^0=2$ for the comparison valuation, and $c=2$ if $z=1$. The reciprocity signs contribute $A^{\delta+\delta'}$ by the odd trace formulas. These are precisely the required changes since $g$ is unchanged. In detail, the ratio of $(-1/o(V_m))$ to its comparison value is $A^\delta$ by the preliminary facts, as $C\equiv1\bmod4$.

If $3\mid t$, then $\delta'=\delta$ and $L$ has valuation one with $o(L)\equiv1\bmod4$. The trace powers of two being removed are identical at both denominators. On $o(L)$, reflection contributes the additional comparison factor $z$ if $\epsilon=-1$, since $(C/o(L))=z$. This cancels the change in the ratio for $(2/o(V_m))$. Indeed if $\delta=0$, negation exchanges the two nonzero classes modulo 3. If $\delta=1$, $m'/3\equiv\epsilon m/3\bmod4$ and the formula for $o(V_{3h})$ gives the same change. Thus the ratio stays fixed, as required. The decrease in $m$ completes the induction.

## Higher powers of two

For (3) replace the larger of $m,t$ by the absolute difference from twice the smaller until $m=t=g$. In a decrease of $t$, the shift multiplies the numerator by $-C^{-rm}$ modulo $o(V_{rm})$, and reflection introduces a minus sign times an even power of $C$. The characters of these multipliers agree between recurrences since the odd denominator parts agree modulo four.

In a decrease of $m$, the trace modulo $o(U_{rt})$ changes by an even power of $C$ using $M^{2rt}=C^{rt}I$ there. When $3\nmid t$, $U_{rt}$ is odd and has the same residue modulo eight in both recurrences. Indeed $U_{2t}=P U_t(P^2+2C,-C^2)$, with both new coefficients fixed modulo eight, and further doublings multiply by traces fixed modulo eight. All changes from reciprocity and removal of twos thus match. When $3\mid t$ the two indices $m,m'$ have identical divisibility by 3, hence the two trace denominators have equal valuations and their odd parts agree modulo eight within each recurrence. Reciprocity again preserves the ratio.

At equality factor
$$
 U_{rg}=U_g \prod_{i=0}^{k-1} V_{2^i g}.
$$
Modulo the odd parts of these factors the trace $V_{rg}$ is respectively
$$
 2(-C^g)^{r/2},\qquad 2C^{rg/2}\ \ (i=0),\qquad
 2(-C^{2^i g})^{r/2^{i+1}}\ \ (1\le i<k).
$$
These follow by raising the scalar matrix powers. When $3\nmid g$ all factors are odd. The reciprocity sign is unchanged in the comparison since their residues agree modulo four. The two changes from the factor 2 at $U_g,V_g$ cancel, and all later factors have fixed residues modulo eight. The only remaining multiplier is $E$ at $V_g$ when $r=2$.

When $3\mid g$, use $V_{rg}/2$ as denominator, which is $1\bmod4$. The numerator has valuation $c+k$ by doubling. Its powers of two contribute $z^{c+1}$ at $r=2$ and 1 otherwise. In the displayed residues divide out the initial 2. At $U_g$ the character of $-C$ is 1. At $V_g$ the contribution is $E z^c$ for $r=2$ and 1 otherwise. The remaining odd parts of doubled traces are $1\bmod4$ and the exponents of $C$ there are even. This gives (3).

# 4. From local signs to global tests

Write $N=2^a3^b M_0$ with $(M_0,6)=1$, $n=\operatorname{rad}(M_0)$, $w=M_0/n$. First suppose $n>1$. Passing to $U_{wi}/U_w,V_{wi}$ replaces the parameters by $V_w,C^w$ by the two roots. These satisfy the original hypotheses since $w$ is odd and prime to 3, the new discriminant is $D U_w^2$, and primes dividing $C$ do not divide $V_w$. Use these new parameters locally throughout this section, including in the comparison sequence. For $b=0,1$ put $L=3^b$. The index sets in the products are
$$
 \mathcal I=\begin{cases}
 \{d:d\mid n\}& b=0,\\
 \{3^b d,3^{b-1}d:d\mid n\}& b\ge1 .
 \end{cases}
$$
By Möbius inversion the product of the **odd** denominator parts represents the square class of the original $A_N$. The denominators are $U_m$ for $a=0$, $V_m$ for $a=1$, and $V_{rm}$ with $r=2^{a-1}$ otherwise, $m\in\mathcal I$. The valuations at two are constant on each layer and cancel in $A_N$. In particular $A_N$ is odd.

**Odd branch.** For $b\le1$ use $U_{Lgu}/U_{Lg}$ for proper $g\mid n$, with $u$ positive odd and prime to $(n/g)U_{Lg}$. For $b\ge2$ use $U_{gu}/U_g$ with $g\mid n$ and $u$ positive odd and prime to $3(n/g)U_g$. The choice of $u$ may also avoid any primes of the corresponding comparison denominator, by CRT within each prescribed unit class. More generally, for $j=Lg$ or $g$, the matrix expansion
$$
 U_{ju}/U_j\equiv u\, U_{j+1}^{u-1}\pmod {U_j}
$$
and strong divisibility show the tests are coprime to all denominators.

At $d\mid n$ let $h=(d,g)$, $v=g/h$. For $b=0$, splitting off $U_h$ from $U_d$ leaves a quotient with trace $V_h$ and second coefficient $C^h$. The $U_h$ contributions cancel by the $2^{\omega(n/g)}$ occurrences of each $h$. On the quotient use (1) with numerator indices $vu,v$ and denominator index $d/h$, which is prime to 3. For $b=1$ split off $U_h$ and $U_{3h}$ on the two layers, cancelling their contributions in the same way. On the first quotient use indices $3vu,3v$, and on the other the trace $V_{3h}$ is divisible by four so the sign is trivial. For $b\ge2$ split off $U_h$ on both layers. The remaining indices $vu,v$ are prime to three. The correction in (1) occurs identically twice since both reduced denominator indices are multiples of 3. Thus the original floor products of F Parts II and VI hold unchanged. We use that their computed bits are independent of the odd trace coefficient.

**Twice branch.** For $b\le1$ test $2V_{2Lt}$ with positive even $t$, and for $b\ge2$ test $V_{2t}$ with $3\nmid t$. Even lifts suffice for the former since the levels are odd. For $b=0$ the ratio (2) for the trace alone gives $z^{[(d,t)\equiv-1\bmod3]}$ at $m=d$. The extra 2 in the numerator contributes $z^{[d\equiv-1\bmod3]}$ by Section 2. With $b=1$ the same holds on that layer, and on $3d$ multiplying by the test factor 2 adds a comparison ratio $Z z^{(d-1)/2}$. Combining with (2), this layer contributes $z^{(d-1)/2+((d,t)-1)/2}$. All the resulting exponents sum to zero modulo two over $d\mid n$ when $\omega(n)\ge2$. Indeed each is a sum of single-prime bits, each repeated an even number of times. At $n=p$ prime the total is constant on $p\nmid t$, which suffices below. With $b\ge2$ the correction in (2) is identical for the two layers and cancels for each $d$.

**Higher branch.** Test $U_{rLt}$ at odd $t$ for $b\le1$, and $U_{rt}$ at odd $t$ prime to three otherwise. On each layer the ratio (3) is constant as $d$ varies. It cancels by the even number of divisors. This proves the required transfer of the higher signs.


# 5. Elimination of a square or an inherited prime times a square

Return to the original parameters. Suppose $n>1$ and the desired witness is absent. Section 1 gives $A_N$ square or $q$ times a square with $q\mid n$ prime. Except when $N$ is a power of the discriminant prime $q$, put $\rho=N/q^{v_q(N)}$ in the inherited case. Then $\rho$ is the rank and $q\equiv\pm1\bmod\rho$. Products of nonzero Jacobi symbols with the same test numerator $T$ therefore give 1 in the square case and $(T/q)$ in the inherited case.

We detail the exact dependencies on F. For $b\le1$ and $n$ composite, F II §§2–3 use the projective doubling bit $j$ of PS §4 to set $H(x)=j[x:1]+j[x/3:1]$. For $b\ge2$ take $H$ to be the sum at levels $3^bn$ and $3^{b-1}n$ of F VI–VII. In both cases $H(1)=0$. In the inherited case $H(qx)=0$ for all permitted arguments by pairing $d,qd$ in the floor sum, since $q\equiv\pm1$ at the reduced levels (F V §2 and VII §4). In the adjacent-level case only $3\nmid x$ is needed. Put $s=L$ if $b\le1$ and $s=1$ otherwise.

## Composite levels and all mixed multiples of nine

The next three paragraphs cover $\omega(n)\ge2$ or $b\ge2$, including $n$ prime in the latter case.

**Odd.** The product bit is $H(sgu)+H(sg)$. With an ordinary square it depends trivially on $u$. Thus $H$ depends only on $(x,n)$ on the permitted arguments. For $b\le1$ this contradicts F II §4 and the tripling obstruction F I. For $b\ge2$ it implies $H(2x)=H(x)$ on the units at 3, impossible by F VII §§2–3.

In the inherited case, if $\rho\nmid swg$ then also $\rho\nmid swqg$ because $(q,\rho)=1$. Compare the tests with original numerators $U_{swgu}/U_{swg}$ and $U_{swqgu}/U_{swqg}$ when $q\nmid g$. Their reductions modulo $q$ agree by Frobenius on the two differences of powers. Choose $u$ simultaneously coprime to the required terms by CRT, since its prescribed class modulo $n/g$ (or $3^bn/g$) is a unit. For $b\ge2$ the rank is divisible by 3, so this works everywhere with $q\nmid g$, including $qg=n$. The second bit is zero and $q\mid g$ positions already vanish. This gives the same contradiction as for a square.

For $b\le1$ take $g=1$ first. Then $\rho\nmid sw$ since $g_0=n/q>1$. As in F V §3, $H$ vanishes on units. At $g=g_0$, $\rho\mid swg_0$ and the matrix expansion gives the character $(u/q)$, because $u$ is odd. The values of $H$ on $(x,n)=g_0$ are thus balanced with doubling difference the bit of $(2/q)$. The four-equation argument of F V §3 applies verbatim. Its only numerical requirement is $q\ge11$, since a prime at least 5 divides $g_0\mid q\pm1$ and $q$ is the largest prime. It forces a constant on $q-3$ of the $q-1$ positions, contradicting balance.

**Twice.** The product bit is $H(4st)$ by F III §3 or VI (2). In the inherited case the original trace in the numerator is unchanged modulo $q$ under $t\mapsto qt$, by Frobenius. The bit at $qt$ vanishes. Thus in either case $H$ vanishes on all permitted arguments, contradicting F I or VII.

**Higher.** The product bit is $H(st)+H(2st)$ up to a constant independent of $t$ by F IV or VI (3). Here $A_N\equiv1\bmod4$ because the odd trace parts are fixed modulo four on each layer and its Möbius weights sum to zero. Hence $q\equiv1\bmod4$ in the inherited case. Also $q\nmid U_w$ by the even rank. Replacing $t$ by $qt$ multiplies $U_{wrst}/U_w$ modulo $q$ by $(D/q)$ via Frobenius. The extra sign has trivial character since $q\equiv1\bmod4$. Comparing the two tests proves doubling invariance. For a square compare instead at $t=n$ when $b\le1$, or use the exact constant-free formula when $b\ge2$. For $b\le1$ the projective transitivity argument in F IV forces $H=0$, contradicting F I. For $b\ge2$ use F VII §§2–3.

## One prime $n=p$ and $b\le1$

Let $f_p(v)$ be the F II §1 bit on odd lifts at $p$, so that
$$
 f_p(v)=\sum_{p/6<i\le p/3}
 (\lfloor vi/p\rfloor+\lfloor2vi/p\rfloor)\pmod2 .
$$
It is even under negation and nonconstant on units. In fact if $p=2^d h\pm1$, $d\ge2$, $h$ odd, $k=2^{d-1}$, then $f_p(k+p)\ne f_p(2k+p)$ by the companion argument in F II §5.

For $a=1$ the product on even $t$ prime to $p$ is a constant times $(-1)^{f_p(4Lt+p)}$ by F III §3 and (2). For an inherited prime the rank is $2L$, so $\alpha^L=-\beta^L\bmod p$ and $\alpha^{2L}=C^L$ there. The test numerator $2V_{2Lwt}\equiv4C^{Lwt}$ is square at even $t$. A square or inherited prime would force $f_p$ constant, impossible.

For $a\ge2$ compare odd $t$ with $p$. In the inherited case $p\equiv1\bmod4$ and the rank is $2rL$. At $h'=wrL$ the two roots have opposite powers, so $(\alpha^{h'})^2=-(-C)^{h'}$ is square modulo $p$ since $h'$ is even. Thus $U_{h't}/U_{h'}$ has character 1 for odd $t$. The product at $t$ equals that at $p$ in both cases. By (3) and the prime comparison of F IV this forces $f_p(v)=f_p(2v+p)$ for odd unit lifts, contradicting the displayed companion test.

For $a=0$ the $g=1$ test has bit $f_p(Lu)+f_p(L)$ by F II and (1). Squareness is impossible. For an inherited prime $p$, either $L=3$ and the rank is 3, or $L=1$, $p\mid D$ and $p\mid w$. In both cases $p\mid U_{Lw}$. The matrix expansion gives sign $(u/p)$, so by varying $u$ and using $f_p(1)=0$ we must have
$$
 (-1)^{f_p(x)}=(x/p)\quad\text{on all units}. \tag{4}
$$

### The only possible character is at five

Here we show (4) implies $p=5$. This step uses only PS §§3–4 and the floor conversion F II (2). At nonzero coordinates write
$$
 J(c,d)=p\{s(c/d,p)-s(c/(2d),p)\},\quad
 K(c,d)=J(c,d)+J(d,c),\quad
 h(c,d)=\frac{J(3c,d)-J(c,d)}2\bmod2,
$$
where $s$ is the Dedekind sum and entries are taken modulo $p$. The $J$ values have common parity $e(p)=[p\equiv\pm3\bmod8]$ and $h(x,1)=f_p(3x)+e(p)$ on odd lifts. By (4), $h(2x,1)-h(x,1)$ is a constant bit $\gamma$. Since $J(d,c)=-J(2c,d)$, tripling either entry changes $K$ by $2\gamma\bmod4$.

For $t\ne0,1,3\bmod p$ set $u=t-1$ and $v=t-3$. Apply the exact PS four-term identity
$$
 K(c,d)=J(c-d,c)-J(c-d,d)
$$
at $(1,t),(3,t),(v,u),(v,3u)$ with coefficients $+,-,-,+$. The left sides sum to zero modulo four. Using $J(-x,y)=-J(x,y)$ and interchange, the right sides combine to
$$
 J(v,3)-J(v,1)+J(u,t)-J(3u,t).
$$
Thus $h(v,3)=h(u,t)$. By (4) the Legendre symbol of $3t(t-1)(t-3)$ is 1 at every such $t$. The nonsingular elliptic curve
$$
 y^2=3t(t-1)(t-3)
$$
would have $2p-2$ points including infinity. Hasse’s bound (J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Theorem V.1.1) gives $p-3\le2\sqrt p$, hence $p\le9$. Negation invariance in (4) gives $p\equiv1\bmod4$, leaving 5. At 5 the four residues do satisfy (4).

For $L=3,p=5$, write $X=V_w$, $Y=C^w$ in the original sequence. The atom is
$$
 A_{15w}=X^8+9X^6Y+26X^4Y^2+24X^2Y^3+Y^4 .
$$
This follows by cancelling the two layers using $V_{3w}=X^3+3XY$. Modulo three its value is 1 since $(X,Y)=1$. It cannot be five times a square. This leaves $L=1,p=5$.


# 6. Small supports and a special case at five

## Indices with only 2 and 3 as prime factors

Here $M_0=1$ and $r=2^{a-1}$ when $a\ge2$. For $a=0,b=1$ the prime 2 first appears at valuation one. For $a\ge2,b=0$ the atom is $V_r\equiv3\bmod4$, $r=2^{a-1}$, with no possible old prime. For $a\ge2,b=1$ the atom is $V_r^2-3C^r\equiv6\bmod8$. Thus removing 2 leaves a nonsquare. An old 3 can occur only for $a=2$ since the rank of 3 divides 2 or 4 when $3\nmid C$ and $3\nmid D$. If 3 divides the discriminant, it can occur only in atoms at powers of 3. The atoms for 6 and 12 are as stated in Section 1. The prime 3, if present in either atom, is old since its rank must be 2 or 4 respectively. Any other odd prime in these atoms is new. The same conclusion holds when $3\mid C$, which precludes the prime 3 altogether.

Suppose $b\ge2$, put $m=3^b$ and on units at three let
$$
 H_*(x)=f_m(x)+f_{m/3}(x)
$$
using odd lifts. Then $H_*(1)=0$ but $H_*(5)=1$. Indeed the floor reciprocity of F II §1 gives $f_{3^j}(5)=f_5(3^j)+1$ for $j\ge1$, and $f_5$ is the Legendre bit. The atom is odd by the equal valuations of the two layers.

For odd indices the only candidate old odd prime is 3. If $3\mid D$ its rank is 3 and it **can** occur at $3^b$. The test $U_t$ for odd $3\nmid t$ has product sign $(-1)^{H_*(t)}$ by (1), since both corrections agree. If $A_m$ is square this fails at 5. If $A_m=3y^2$, the repeated-root formula gives $U_t\equiv t(P/2)^{t-1}\bmod3$. Its character changes on negating the residue of $t$, contrary to evenness of $H_*$. Both signs are represented by odd positive lifts.

For $a=1$ the test $V_{2t}$ with $3\nmid t$ has product sign $(-1)^{H_*(4t)}$ by (2) and F VI (7) applied to the two individual denominators. If 3 occurs it has rank 2 so $3\mid P$ and $V_{2t}\equiv2 C^t\bmod3$. At even $t$ its character is constant. Those $4t$ run through all the required residues. Neither a square nor 3 times a square is possible.

For $a\ge2$, $A_N=V_{r3^{b-1}}^2-3C^{r3^{b-1}}$. If 3 divides this atom it divides the trace, hence $A_N/3\equiv-1\bmod3$. A square atom would make $H_*(t)=H_*(2t)$ on all units at three by (3) and F VI (8) on the two layers. But 2 generates the units modulo $3^b$, since $v_3(4^{3^i}-1)=i+1$ by induction. This contradicts the two values above.

## The powers of five

For $N=5^j$ with $j\ge2$ and $5\mid D$ put $w=5^{j-1}$, $X=V_w$, $Y=C^w$. A failure would therefore require
$$
 A_N=X^4+3X^2Y+Y^2=5y^2. \tag{5}
$$
Any prime $\ell\mid C$ gives a nonzero fourth power on the left modulo $\ell$, and any prime $\ell\mid X$ gives a nonzero square. Since $5\nmid PC$ and $P\mid X$, every prime dividing $PC$ must be $\pm1\bmod5$ by quadratic reciprocity. This condition is necessary only.

**Resolution at $C=1$.** We show that any positive integer $X$ with $X^4+3X^2+1=5y^2$ equals 1. Take $y>0$. Then $(2X^2+3)^2=5+20y^2$ and $z'=(2X^2+3)/5$ is integral. The equation
$$
 (2y)^2-5(z')^2=-1
$$
implies $2y+z'\sqrt5=(2+\sqrt5)^k$ for odd $k>0$ by the ordinary Pell equation (the continued fraction of $\sqrt5$ is $[2;\overline4]$). Thus $z'=F_{3k}/2$ in ordinary Fibonacci notation and $4X^2=5F_{3k}-6$.

If $k>1$, write $k=\epsilon+2^d h$ with $\epsilon=\pm1$, $d\ge2$ and $h$ odd. For the ordinary Fibonacci matrix $M_1$ and companion $L_i$, we have $M_1^{2^d}=-I$ modulo $L_{2^{d-1}}$ by Cayley–Hamilton. The modulus is $3\bmod4$ by doubling from $L_2=3$. Therefore $F_{3k}\equiv-F_{3\epsilon}=-2$ there and $X^2\equiv-4$, impossible at a prime $3\bmod4$ dividing the modulus. Hence $k=1$ and $X=1$. But $V_w(P,1)\ge V_5(1,1)=11$. This removes every remaining case for the odd-coefficient Fibonacci family.

# 7. A separate obstruction at index 25

This section uses no projective identities, modular forms or conjectural results. For the ring of integers and prime decomposition in real cyclotomic fields see L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Ch. 2. We also use Minkowski’s ideal bound and Dirichlet’s unit theorem.

**Proposition.** Suppose $P>0$ is odd, $(P,C)=1$, $P^2+4C>0$, and $C\not\equiv0\bmod4$. At $j=2$ the term $U_{5^j}$ has a new prime of odd multiplicity outside the discriminant. For odd $C$ this conclusion holds for every $j\ge2$.

It suffices to exclude both a square and five times a square at $A_{25}$. Indeed at $5^j$ the atom equals $A_{25}$ for the coefficients $V_{5^{j-2}},C^{5^{j-2}}$ by taking powers of the roots. The trace is odd by period three when $C$ is odd, or directly by reduction modulo two otherwise. The new coefficients are coprime and have positive discriminant. For odd $C$ or $j=2$ the substitution preserves the class of $C$ modulo four. For even $C$ and $j>2$ it does not. For example $(1,2)$ becomes $(31,32)$ at $j=3$. The separate audit note proposes a full-conductor argument for this case. The atom is odd because 3 does not divide the index. By Section 1 the only possible inherited prime or discriminant prime is 5.

## The field and a norm identity

Put $\theta=2\cos(\pi/25)$, $K=\mathbb Q(\theta)=\mathbb Q(\zeta_{25})^+$ and
$$
 g(X)=X^5-5X^3+5X,\qquad f(X)=g(X)^2-g(X)-1.
$$
Here $g(\theta)=2\cos(\pi/5)$, so $f$ is the minimal polynomial by degree. We have $\mathcal O_K=\mathbb Z[\theta]$ and $\operatorname{disc} f=5^{17}$ (also by taking the resultant with $f'$). The ten conjugates are $2\cos(k\pi/25)$ for
$$
 k\in I=(1,3,7,9,11,13,17,19,21,23).
$$
Set $\lambda=2+\theta$, of norm 5, and $B=P^2+C(2-\theta)$. Both elements are positive at every real embedding by the discriminant hypothesis. We have
$$
 \operatorname{Norm}(B)= C^{10} f(2+P^2/C)= A_{25}.
$$
Indeed $g(2+P^2/C)=2+V_5^2/C^5$ by expansion, and $A_{25}=V_5^4+3C^5 V_5^2+C^{10}$.

## Principal ideals and signs

Minkowski gives an integral ideal of norm at most $10!\sqrt{5^{17}}/10^{10}<317$ in every class. Away from 5 the residue degree at $\ell$ is the least $d>0$ with $\ell^d\equiv\pm1\bmod25$. Thus the prime ideal norms up to 316 are exactly the first column below. The second column gives elements of those norms, verified by taking determinants of multiplication in the power basis.

| Norm | Element |
| ---: | :--- |
| 5 | $2+\theta$ |
| 49 | $-1+2\theta+2\theta^2$ |
| 101 | $1-2\theta-2\theta^2+\theta^3$ |
| 149 | $1+\theta^2+\theta^3$ |
| 151 | $-1+2\theta+\theta^2$ |
| 199 | $-2+2\theta^2+\theta^3$ |
| 251 | $-1-\theta+2\theta^2+\theta^3$ |

The element of norm 49 generates a prime ideal because 7 has residue degree two. All primes over each rational prime are conjugate and 5 is totally ramified. Thus the class group is trivial.

The conjugates of $\theta$ are units since its norm is $-1$. Their signature matrix has entry 1 for $13\le ik\bmod50\le37$ (negative cosine), 0 otherwise, with $i,k\in I$. Encoding the first column as the least significant bit, the rows in hexadecimal are

~~~text
3e0  31c  0da  0ae  156  169  0b5  24d  233  383
~~~

Binary elimination gives rank ten. By Dirichlet's unit theorem the units modulo squares have dimension ten, including the sign of $-1$. Hence every totally positive unit is a square.

## From the norm to a square modulo four

If a prime ideal above $\ell\ne5$ divides $B$, then $\ell\nmid C$ and $\theta\equiv 2+P^2/C$ there. Since $\mathcal O_K=\mathbb Z[\theta]$, there is only one such prime ideal above $\ell$, of degree one. At 5 the prime is unique and has degree one as well. Thus, if $\operatorname{Norm}(B)$ is a square or five times a square, the ideal of $B$ or $B/\lambda$, respectively, is an integral square ideal. Principality and total positivity now give
$$
 B=S^2\quad\text{or}\quad B=\lambda S^2,\qquad S\in\mathcal O_K.
$$

The prime 2 has residue degree ten, so the square root modulo 2 is unique. Let
$$
 b=\theta^7+\theta^6+\theta^4+\theta^2+\theta,\qquad a=\theta b .
$$
For odd $C$, candidate roots modulo 2 are $a+1$ in the first case and $b+1$ in the second. For $C\equiv2\bmod4$ they are $1$ and $b$. The following table verifies these assertions and the obstruction simultaneously. For the indicated candidate $s$, reduce $s^2-B$ or $\lambda s^2-B$ in the power basis modulo four. Every coefficient is 0 or 2. Encode the positions having coefficient 2 by a hexadecimal mask with constant coefficient in the lowest bit.

| $C\bmod4$ | $s$ | $s^2-B$ | $s$ | $\lambda s^2-B$ |
| ---: | :---: | :---: | :---: | :---: |
| 1 | $a+1$ | 1ac | $b+1$ | 1af |
| 3 | $a+1$ | 1ae | $b+1$ | 1ad |
| 2 | $1$ | 002 | $b$ | 003 |

Each mask is nonzero. Changing a lift by twice an algebraic integer leaves its square unchanged modulo four. Hence neither equality can hold. This proves the proposition. The code in field25.py reproduces the table and all finite field arithmetic above with integers only. For $C\equiv0\bmod4$ the first mask would be zero, so this proof does not give both exclusions there.

# 8. Scope and evidence

Section 7 resolves the last case in Section 6. The claim in Section 1 concerns first appearances. To require primes outside the discriminant as well, the only extra possible issue above 12 is $N=p$ with $p\mid D$. A failure would require $A_p=U_p$ square or $p$ times a square. The former contradicts nonconstancy of $f_p$. In the latter case $U_u\equiv u(P/2)^{u-1}\bmod p$ at odd $u$, giving exactly (4) by the same $g=1$ test. Its contradiction applies because $p>5$. Thus the proposed threshold 13 also works under the stricter convention.

## Reduction of all square products to six indices

For $U$, any finite subset of positive indices with square product must be contained in
$$
 \{1,2,3,4,6,12\}.
$$
To see this, remove those indices temporarily and take the largest remaining index $i$, if one exists. It has a new prime of odd multiplicity. Its rank $i$ cannot divide 12, so the prime cannot occur in any of the removed terms by strong divisibility. Nor does it divide any smaller term, a contradiction. It therefore suffices to test the 64 subsets of these six indices for any given pair. For $V$ the corresponding set is $\{1,2,3,6\}$ by the same argument at $2i$ and $U_{2j}=U_j V_j$. Here $2i$ is outside the six-index set whenever $i$ is outside the four-index set.

For ordinary Lucas numbers $V_1,V_2,V_3,V_6$ are $1,3,4,18$. The factors 3 and 18 are independent modulo squares by their valuations at 2 and 3. Hence the only square products of distinct positive-index Lucas numbers are the empty product and the products on $\{1\},\{3\},\{1,3\}$.

## Checks and limitations

The direct test in direct.py strips every prime seen earlier by repeated gcd and division, using only divisors of the index. It found failures only at 6 and 12 across 1,701,770 terms in 9,835 sequences. The local character tests in characters.py check (1)–(3) at 866,500 positions in 500 sequences. The script products.py compares 2,899 full symbol products or ratios with predictions from the floor sums. It also tests every subset of the first 16 ordinary Lucas terms. These samples are diagnostics. They do not establish uniformity or replace review of the inputs from F.

The full claim here does not address other parameter classes such as even $P$, or nonreal characteristic roots. The proof at 25 covers some further values of $C$ at powers of five only.
