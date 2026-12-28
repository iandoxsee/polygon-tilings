---
title: "First appearances for odd Lucas coefficients in the other residue class"
author: "Ian Doxsee"
subtitle: "Research draft for independent review · Extensive assistance from Astra 6.3"
geometry: margin=0.91in
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. Proposed theorem

Take coprime integers $P>0$ odd and $C\equiv3\bmod4$ of either sign, with $D=P^2+4C>0$. Write
$$
 U_0=0,\quad U_1=1,\qquad V_0=2,\quad V_1=P,\qquad
 X_{j+2}=P X_{j+1}+C X_j\quad(X=U,V).
$$
Here $Q=-C$ in the convention using a minus sign. For $N>2$, call a prime a witness if it divides $U_N$ with odd exponent and no earlier positive-index term.

**Proposed classification.** Every $N>2$ has a witness except possibly $3,6,10$. At those three indices, a witness exists exactly when the integer in the right column is nonsquare.

| Index | Integer to test |
| ---: | :--- |
| 3 | $P^2+C$ |
| 6 | $P^2+3C$ after removing all powers of 2 and 3 |
| 10 | $P^4+5P^2C+5C^2$ after removing all powers of 5 |

All three exceptions occur. At $(P,C)=(1,3)$ the third term is 4. At $(3,-1)$ the sixth term is 144. At $(5,19)$ the index-ten atom is $4805=5\cdot31^2$ and 5 already divides $U_2$. Thus **11 would be the sharp uniform threshold** in this class. The proof also supplies witnesses outside the discriminant at all indices above 10. For $V_j$ use $U_{2j}=U_jV_j$ to obtain first appearances of odd multiplicity at every $j\ge6$.

This draft depends on specific arguments of the [Fibonacci manuscript and its background supplement PS](https://github.com/iandoxsee/polygon-tilings/tree/7bee7402aa481503d3f631f87daae1ae934a1b59/working-notes/fibonacci), called F, and the [first Lucas extension](https://github.com/iandoxsee/polygon-tilings/tree/690da4311c74fd892b4c37196c35e983b9480228/working-notes/lucas), called L. The projective and modular arguments in F and the degree-ten arithmetic in L require independent review. This is a proposed proof without a claim of priority. The project used Astra 6.3 extensively, with additional assistance from ChatGPT and Codex for mathematical exploration, derivation, testing and writing.

## The change of roles

Put $A_N=\prod_{d\mid N} U_{N/d}^{\mu(d)}$. The roots $\alpha,\beta$ are real with $\alpha>|\beta|$ and product $Q$. Thus $A_N=\Phi_N(\alpha,\beta)$ for $N>1$, a positive integer. By L §1 an old odd prime $q\mid A_N$ must be the largest prime factor of $N$. For $q\nmid D$ its rank is $\rho=N/q^{v_q(N)}$ and $\rho\mid q\pm1$. A discriminant prime $q$ has rank $q$ and occurs only at powers of $q$ in the atoms. Neither sequence has primes from $Q$. Every new prime has identical valuations in $A_N,U_N$.

The change from $C\equiv1$ to $3\bmod4$ **exchanges the two tests**. The odd-index atom now uses the even trace $V_{2t}$ against denominators $U_m$. The twice-odd atom uses quotients of odd traces against denominators $V_m$. This exchange changes the possible inherited-prime exceptions.

# 2. Comparison with ordinary Fibonacci numbers

Let $F_j,L_j$ denote ordinary Fibonacci numbers and their companion ($P=C=1$), respectively. For odd positive $m$ put $T_m=V_m/P$. Let $o(x)$ denote the odd part, and $(x/y)$ the Jacobi symbol when a character is intended, including value 1 at denominator 1. Define
$$
 z=(2/|Q|),\quad E=(Q/P),\quad A=(-1/o(U_3)),\quad Z=(2/o(U_3)),
 \qquad R(i)=(-1/i)(-z)^{[i\equiv-1\bmod3]}
$$
for odd $i$ prime to 3. Use $g=(m,t)$ for a gcd. Brackets are indicators. The following products of two symbols express ratios of signs.

**Odd traces.** For odd positive $t$ prime to $m$,
$$
 (T_t/o(T_m))(F_t/o(F_m))=
 \begin{cases}
  1&3\nmid m,\\
  R(t)&3\mid m.
 \end{cases} \tag{1}
$$

**Even traces.** For $t\ge0$,
$$
 (V_{2t}/o(U_m))(L_{2t}/o(L_m))=
 \begin{cases}
 R(g) A^{[3\mid m]}&3\nmid g,\\
 Z z^{(g/3-1)/2}&3\mid g .
 \end{cases} \tag{2}
$$

**Higher powers of two.** For $r=2^k\ge2$, $t>0$ odd,
$$
 (U_{rt}/o(V_{rm}))(F_{rt}/o(L_{rm}))=
 \begin{cases}
 B_r J_r^{[3\mid m]} &3\nmid g,\\
 E(-1/o(V_3))&3\mid g,\ r=2,\\
 1&3\mid g,\ r>2,
 \end{cases} \tag{3}
$$
where $B_2=E(2/P)$, $J_2=(-2/P)$, and $B_r=J_r=-(-2/P)$ for $r>2$.


## Preliminary facts

Write $M=\left(\begin{smallmatrix}P&-Q\\1&0\end{smallmatrix}\right)$. Modulo $U_j$, $M^j$ is scalar with square $Q^j I$. Modulo $V_j$, $M^{2j}=-Q^j I$. These follow from Cayley–Hamilton and $M^j=U_j M-Q U_{j-1}I$. They give nonvanishing of the mixed symbols by comparing $M^{4tm}$ in (2) and $M^{2rtm}$ in (3) at any common odd prime. At $t=0$ in (2) this is immediate. For odd $i,j$ the gcd of $V_i,V_j$ equals $V_{(i,j)}$. Indeed $V_{i+2j}\equiv-Q^j V_i\bmod V_j$, reflection changes by a power of $Q$, and signed Euclidean reduction ends at equality. Also $T_i\equiv i C^{(i-1)/2}\bmod P$ by the trace polynomial. Therefore $(T_i,T_j)=1$ when $(i,j)=1$, including at primes dividing $P$.

As $Q\equiv1\bmod4$, reciprocity gives
$$
 (Q/o(x))=(x/|Q|)z^{v_2(x)}
$$
for positive $x$ prime to $Q$. For $x=U_j,V_j$ the first factor is $E^{j-1},E^j$ respectively, and for $x=T_j$ it is 1 at odd $j$.

The terms $U_j,V_j$ are even exactly at multiples of 3. At odd multiples of three $U_j$ has valuation $c=v_2(U_3)\ge2$ and $V_j$ has valuation 1. For odd $h$,
$$
 o(U_{3h})\equiv o(U_3) h Q^{3(h-1)/2}\bmod8,\quad
 o(V_{3h})\equiv o(V_3)\bmod4,\quad
 (-1/o(T_{3h}))=-z .
$$
In fact $U_{3h}/U_3=U_h(V_3,C^3)$. The latter at odd $h$ is homogeneous of degree $(h-1)/2$ in $V_3^2,Q^3$. Since $V_3^2\equiv4Q^3\bmod8$, evaluate the normalized polynomial at trace 2 and determinant 1 to get $h$. The odd trace quotient $V_{3h}/V_3\equiv h C^{3(h-1)/2}\equiv1\bmod4$ follows from the linear term. Finally $T_3/2=(P^2+3C)/2$ gives the claimed sign. Notice that $z^c=1$ because $z=-1$ forces $c=2$.

At $j=1,5,7,11\bmod12$ the residues of $U_j$ modulo eight are $1,C,1,C$, and those of $T_j$ are $1,1+4[Q\equiv5\bmod8],1,1+4[Q\equiv5\bmod8]$, respectively. Check the first period by recurrence, using $P^2\equiv1\bmod8$, and use $M^{12}\equiv I\bmod8$ by squaring $M^3\equiv I\bmod2$ twice. In particular
$$
 (2/U_j)(2/L_j)=(2/T_j)(2/F_j)=R(j).
$$
For $3\nmid i$, $V_{2i}\equiv7\bmod8$ by doubling. For $3\mid i$, $V_{2i}$ has valuation one with odd part $2-Q\bmod8$ if $i$ is odd and $1\bmod8$ otherwise. The corresponding ordinary $L_{2i}$ has residue 3 or 7 if $3\nmid i$ according as $i$ is odd or even, and odd part $1\bmod8$ at $3\mid i$.

# 3. Proofs of the comparisons

## Odd traces

Adding $2m$ to $t$ multiplies $T_t$ modulo $T_m$ by $-Q^m$ using $T_{t+2m}=V_{m+t}T_m-Q^m T_t$. This changes its symbol by $(-1)^{[3\mid m]}$. Reflection gives $T_{-t}=Q^{-t}T_t$, with factor $z^{[3\mid m]}$. The comparison Fibonacci sign is invariant under both operations, by F II §1. These changes agree with (1), since $R(-t)=zR(t)$ on odd lifts at units of 3.

Under interchange, at most one index is divisible by 3, so the reciprocity sign at the two odd parts is 1 for each sequence. Restoring the two-parts gives exactly the ratio $R(i)$ at the index $i$ prime to three if one index is divisible by three. This proves (1) by descent to denominator 1.

We shall also use the following variant. At any **even** positive trace coefficient $B$, coprime to an odd second coefficient $C'\equiv3\bmod4$ with positive discriminant, the normalized odd traces $V_j(B,C')/B$ are $j(C')^{(j-1)/2}\equiv1\bmod4$ modulo four. The same descent gives character 1 at all coprime odd arguments, since the determinant has character 1 by reciprocity and the traces after normalization are odd.

## Even traces

On adding $m$ to $t$ in (2) the numerator is multiplied modulo $U_m$ by $Q^m$, of character 1 by $z^c=1$. Reflection contributes an even power of $Q$. The comparison sign too is invariant, using $M_1^{2m}=I\bmod L_m$ for the Fibonacci matrix. Reduce to $0\le t<m/2$. At zero (2) follows directly from the preliminary facts, using $o(L_{3h})\equiv h\bmod8$ for odd $h$.

If $t>0$, put $m'=|m-4t|$, $\epsilon=\operatorname{sgn}(m-4t)$ and $W=V_{2t}$. On $o(W)$, $U_{m'}$ equals $U_m$ times $-Q^{-2t}$ for $\epsilon=1$, and times $Q^{m'-2t}$ otherwise. This uses $U_{-j}=-Q^{-j}U_j$. On the comparison side, $L_{m'}\equiv-\epsilon L_m\bmod o(L_{2t})$.

If $3\nmid t$, both trace numerators are $3\bmod4$ and $(Q/W)=1$. The signs of the full denominator changes therefore agree after reciprocity. Removing powers of two makes no change since $(2/W)=1$ and the comparison denominator has even valuation. The reciprocity signs contribute $A^{[3\mid m]+[3\mid m']}$, since $(-1/o(U_j))(-1/o(L_j))=A^{[3\mid j]}$ for odd $j$. This is the required change in (2).

If $3\mid t$, $m$ and $m'$ have the same divisibility by three. Both numerators have valuation one and odd parts $1\bmod4$. The powers removed from the denominators are unchanged. The additional factor in the comparison of full denominator changes is $(Q/o(W))=z$ if $\epsilon=-1$, and 1 otherwise. This is cancelled by the change in the ratio of the characters of 2. Indeed the latter ratio is $R(m)$ if $3\nmid m$, and $Z z^{(m/3-1)/2}$ otherwise. Under the change to $m'$ the argument $m$ is congruent up to $\epsilon$ modulo 12 in the first case, and $m/3$ up to $\epsilon$ modulo four in the second. The right side of (2) stays fixed as required. Induction on $m$ proves the formula.


## Higher powers of two

Reduce the larger index of $t,m$ by twice the smaller and take absolute value, reaching $t=m=g$. When reducing $t$, the numerator changes by a minus sign times an even power of $Q$ and another minus sign times an even power in case of reflection. The same minus signs occur in the comparison and the denominator odd parts match modulo four. When reducing $m$, the trace changes by an even power of $Q$ modulo $o(U_{rt})$ by the scalar matrix identity. If $3\mid t$ the valuations of the two denominators agree and their odd parts agree modulo eight within each sequence, so the signs after reciprocity are unchanged.

If $3\nmid t$, $U_{rt},F_{rt}$ are odd. Write $m'=|m-2t|$. The joint correction from reciprocity and the removed twos is
$$
 \big((-2/U_{rt})(-2/F_{rt})\big)^{[3\mid m]+[3\mid m']}.
$$
The parenthesis equals $J_r$. Indeed $U_{2t}=P U_t(P^2-2Q,-Q^2)$ where the new trace has odd square $1\bmod8$ and the determinant is $1\bmod8$. The odd-index polynomial therefore agrees modulo eight with $F_{2t}$ after removing $P$. The first doubling introduces the further ratio $(-2/7)(-2/3)=-1$ from the traces at $2t$, with all later ratios 1. This is precisely the change in (3).

For clarity, at equality $m=t=g$, factor $U_{rg}=U_g\prod_{i=0}^{k-1}V_{2^ig}$. Modulo the odd parts of these factors, $V_{rg}$ equals respectively
$$
 2Q^{rg/2},\qquad
 2(-Q^g)^{r/2}\quad(i=0),\qquad
 2(-Q^{2^ig})^{r/2^{i+1}}\quad(1\le i<k).
$$
Use the analogous evaluations with $Q=-1$ for the comparison.

If $3\nmid g$ all factors are odd. Reversing the two symbols by reciprocity contributes $(-1/P)$, since $U_{rg}\equiv P F_{rg}\bmod4$ and the trace denominators are $3\bmod4$. The initial factors 2 in the first two evaluations together contribute $(2/P)$ since the two $R(g)$ cancel. The powers after those factors contribute $E(-1/P)$ at $r=2$, and 1 otherwise. Here $(Q/U_g)=1$, $(Q/V_g)=E$, $V_g\equiv P\bmod4$ and $F_g\equiv1\bmod4$. When $k>1$ the remaining factors give a joint $-1$ at $i=1$ from $(2/7)(2/3)$ and no further change, because the signs on the last trace agree. Thus the ratio is $B_r$.

If $3\mid g$, both denominators are divided by two and their odd parts are $1\bmod4$. The numerator $U_{rg}$ has valuation $c+k$ and the resulting powers of two give $z$ at $r=2$ and 1 otherwise since $z^c=1$. Remove the initial 2 in each displayed evaluation. At $U_g$ the sign is 1 since $(Q/o(U_g))=1$, and on the comparison side $o(F_g)\equiv1\bmod4$. At $V_g$ the sign is $E z(-1/o(V_3))$ for $r=2$ and 1 otherwise, against sign 1 on the comparison side. All remaining traces have odd parts $1\bmod4$ and even powers of $Q$ in the evaluations. This proves (3).

# 4. Global sign tests

Write $N=2^a3^b M_0$, $(M_0,6)=1$, $n=\operatorname{rad}(M_0)$, $w=M_0/n$. Assume $n>1$ for now. Replace $P,C$ locally by $V_w,C^w$, so that the local sequences are $U_{wi}/U_w,V_{wi}$ in original terms. These replacements preserve all hypotheses. Put $s=3$ if $b=1$ and $s=1$ otherwise. Index the denominators by
$$
 m\in\mathcal I=\begin{cases}
 d,\ d\mid n& b=0,\\
 3^b d,3^{b-1}d,\ d\mid n&b\ge1.
 \end{cases}
$$
For $a=0,1,\ge2$ respectively use $U_m,V_m,V_{rm}$, where $r=2^{a-1}$ in the last case. Their valuations at two are constant on each layer. Thus Möbius inversion gives $A_N$ odd and in the square class of the product of their odd parts, as the alternating exponents on each layer sum to zero. If a witness is absent, then $A_N$ is a square or $q$ times a square for the largest prime $q\mid n$. In the latter case the total test sign must equal the character of the numerator modulo $q$.

**Odd $N$.** Use numerator $2V_{2st}$ at $b\le1$ and $V_{2t}$ with $3\nmid t$ at $b\ge2$. For $b=0$, at $d\mid n$, comparison with the $2L_{2t}$ test incurs $R((t,d))R(d)$ by (2). For $b=1$ the same factors occur on the lower layer, and the upper layer gives
$$
 z^{((t,d)-1)/2+(d-1)/2}
$$
by (2) and the ratio for the extra 2. Each sign exponent is a sum of single-prime contributions, since $R$ and $(-1/\cdot)$ are multiplicative on positive odd integers prime to 3. These sums vanish over $d\mid n$ if $\omega(n)\ge2$. If $n=p$ is prime the total is constant for $p\nmid t$. When $b\ge2$ both layers have identical corrections by (2), so each pair cancels.

**Exactly one power of two.** For $b\le1$ take $g$ a proper divisor of $n$, and for $b\ge2$ any $g\mid n$. Use the numerator
$$
 R_g(u)=V_{sgu}/V_{sg}
$$
for positive odd $u$ coprime to $(n/g)V_{sg}$, also prime to 3 if $b\ge2$. The trace polynomial gives $R_g(u)\equiv u C^{sg(u-1)/2}\bmod V_{sg}$. This proves coprimality against $V_{sg}$, and the gcd law proves it against all denominators. The corresponding denominator in the comparison can be avoided as well, by CRT within each prescribed unit class.

Put $h=(g,d)$ and $v=g/h$. For $b=0$ split off $V_h$ from $V_d$. This part cancels since each $h$ occurs $2^{\omega(n/g)}$ times. On the remaining quotient the local sequence has normalized traces with parameters $(V_h,C^h)$, and numerator indices $vu,v$ against denominator index $d/h$. By (1) their signs give the F II §1 floor bits $f_{d/h}(vu)+f_{d/h}(v)$, where
$$
 f_m(x)=\sum_{m/6<i\le m/3}(\lfloor xi/m\rfloor+\lfloor2xi/m\rfloor)\pmod2
$$
uses odd lifts. For $b=1$ also split off $V_{3h}$ on the upper layer. This layer contributes sign 1 by the even-coefficient variant of (1), and the lower one gives the same floor bits with arguments $3vu,3v$. For $b\ge2$ split off $V_h$ from both layers. Those parts cancel in pairs and the corrections in (1) for arguments $vu,v$ agree at both remaining denominators. Thus in all cases the sign is exactly the former odd-index test of F II and VI.

**Higher powers.** Use $U_{rst}$ for odd $t$ with $3\nmid t$ if $b\ge2$. The ratio (3) is constant on each layer, so the signs are exactly those of F IV and VI.


# 5. Using the tests

Return to original parameters. For $\omega(n)\ge2$ or $b\ge2$ use the same affine bit $H$ as in L §5. Explicitly for $x$ modulo $n$ if $b\le1$, or $x$ modulo $3^b n$ prime to 3 if $b\ge2$, write $h=(x,d)$, $m=d/h$ at each $d\mid n$ and sum the following bits over $d$:
$$
 \begin{cases}
 f_m(x/h)+[m\equiv\pm3\bmod8] &b\le1,\\
 f_{3^b m}(x/h)+f_{3^{b-1}m}(x/h)&b\ge2 .
 \end{cases}
$$
In both settings $H(1)=0$, and in the inherited case $H(qx)=0$ by pairing $d,qd$, since $q$ acts by a sign modulo the reduced levels. Here the rank $\rho$ is divisible by $n/q$ and also by $3^b$ for $b\ge2$.

The global tests for $a=0,1,\ge2$ give respectively the bits
$$
 H(4st),\qquad H(sgu)+H(sg),\qquad H(st)+H(2st)+\kappa,
$$
where $\kappa$ is independent of $t$ and is zero for $b\ge2$. This is the conversion in F III §3, II §§3 and 5, IV, VI (1)–(3), with the comparisons of Section 4 above. The following uses the contradictions proved in F. When $b\le1$, doubling invariance of $H$ is impossible by the transitivity argument of F IV and the tripling obstruction F I. For $b\ge2$ the same conclusion on positions prime to three follows from F VII §§2–3.

For odd $N$, a square would force $H=0$. With an inherited prime, replacing $t$ by $qt$ preserves the character by $V_{qj}\equiv V_j\bmod q$, and forces the same contradiction. For $a\ge2$, the argument of L §5 applies unchanged. In detail $A_N\equiv1\bmod4$ as the odd trace parts are constant modulo four on each layer, so any inherited $q$ is $1\bmod4$. Here $q\nmid U_w$ by the even rank. Replacing $t$ by $qt$ changes the original test $U_{wrst}/U_w$ modulo $q$ by factor $(D/q)$, a sign of trivial character. Thus comparison forces doubling invariance. For a square compare with $t=n$ at $b\le1$, or use $\kappa=0$ otherwise.

For $a=1$ a square forces $H$ to depend only on $(x,n)$, hence doubling invariance. In the inherited case compare the tests
$$
 \frac{V_{wsgu}}{V_{wsg}},\qquad
 \frac{V_{wsqgu}}{V_{wsqg}}
$$
when $q\nmid g$ and $q\nmid V_{wsg}$. These ratios agree modulo $q$ by Frobenius. For $b\ge2$ the rank contains 3, so $q\nmid V_{wsg}$ since $V_{wsg}\mid U_{2wsg}$. Thus the second bit vanishes, proving doubling invariance also in this case (positions with $q\mid g$ already vanish). Choose $u$ by CRT to satisfy all coprimality conditions for both tests.

For $b\le1$ put $g_0=n/q>1$. The rank $\rho=2s M_0/q^{v_q(M_0)}$ does not divide $2ws$, so the comparison works at $g=1$ and gives $H=0$ on units. At $g=g_0$, the trace $V_{wsg_0}$ vanishes modulo $q$ because $\rho\mid2wsg_0$ and $\rho\nmid wsg_0$. Its quotient test has character
$$
 (u/q)(C/q)^{(u-1)/2}
$$
by the trace polynomial and oddness of $wsg_0$. One can prescribe either odd residue class modulo 4 independently of the unit class modulo $q$ by CRT. Thus $(C/q)=1$. We obtain exactly the balanced character and doubling difference on $(x,n)=g_0$ of F V §3. Its four-equation argument applies since $q\ge11$ (the number $q\pm1$ has a prime factor at least 5). It forces constancy at $q-3$ out of the $q-1$ positions, contradicting balance.

## One large prime with $b\le1$

Write $n=p>3$. For $a=0$ and $p\nmid t$ the product is a fixed sign times $(-1)^{f_p(4st)}$. It cannot be constant even on positive even $t$ by F II §5. Yet any inherited $p$ would give a constant character there. Indeed either the rank is 3 with $s=3$, so $\alpha^3=\beta^3$ modulo $p$, or $p\mid D$, in which case the roots coincide from the start. Thus $2V_{2wst}$ is four times a square modulo $p$. The same applies if one excludes the discriminant prime at $N=p$.

For $a\ge2$ the prime-level proof of L §5 is unchanged by (3), since the comparison is constant on each layer. In the inherited case $p\equiv1\bmod4$ and $\rho=2rs$. At $i=wrs$ the two root powers are opposite, with $(\alpha^i)^2=-Q^i$ a square in the base field since $i$ is even. Hence $U_{it}/U_i$ has constant character at odd $t$. Comparing with $t=p$ in either case forces $f_p(x)=f_p(2x)$ on odd lifts, contrary to the explicit companion test of F IV.

For $a=1$ the sign bit is $f_p(su)+f_p(s)$, excluding a square. An inherited prime has rank $2s$ so $p\mid V_{ws}$. As above the quotient character forces $(C/p)=1$ and then $(-1)^{f_p(x)}=(x/p)$ on units by $f_p(1)=0$. By the elliptic-curve argument of L §5 this requires $p=5$. If $s=3$ then $5\mid P^2+3C$ and $5\nmid P$, hence $C\equiv- P^2/3\bmod5$ is nonsquare, impossible.

This leaves $N=2\cdot5^j$. For $j=1$ the atom is $P^4+5P^2 C+5 C^2$, odd and divisible by 5 only if $5\mid P$. This proves the stated test. The following independent argument handles every $j\ge2$.

# 6. A norm obstruction at 50

For odd $P,C$ of either residue class with the same coprimality and positivity hypotheses, every $2\cdot5^j$, $j\ge2$, has a witness outside the discriminant. Pass to the parameters $V_w,C^w$ at $w=5^{j-2}$. Both are odd since $3\nmid w$, and the new atom at 50 is the original atom by Möbius inversion. Only 5 could be inherited since the atom is odd. It suffices to exclude both a square and five times a square.

Use the field, notation and verified finite tables of L §7, with $\theta=2\cos(\pi/25)$ and $\lambda=2+\theta$. Since $\Phi_{50}(X,Y)=\Phi_{25}(X,-Y)$, pairing conjugate roots gives
$$
 A_{50}=\operatorname{Norm}_{\mathbb Q(\theta)/\mathbb Q}
 \big(P^2+C(2+\theta)\big).
$$
Indeed at 25 the factors are $\alpha^2+\beta^2-(\zeta+\zeta^{-1})\alpha\beta$ with $\zeta$ primitive of order 25. The conjugates of $\theta$ are the negatives of the corresponding real sums, and changing $\beta$ to $-\beta$ changes only the sign of the last term.

The element $B'=P^2+C(2+\theta)$ is totally positive since $0<2+\theta'<4$ at every conjugate. At every prime dividing its norm, $C$ is a unit since $(P,C)=1$. Thus the same degree-one uniqueness and class-number and signature arguments in L §7 give $B'=S^2$ or $B'=\lambda S^2$ for an integral $S$. But
$$
 B'\equiv P^2-C(2-\theta)\pmod4 .
$$
The obstruction table of L §7 for the coefficient $-C$ excludes both possibilities. Only its modulo-four calculation is used at the negated coefficient, without any positivity requirement on that other recurrence.


# 7. Indices supported on 2 and 3

Suppose $M_0=1$. The third term is coprime to $P$, and $A_6=P^2+3C$ has valuation one at 2. In $A_6$ the prime 2 is old, and 3 is also old whenever present because it then divides $P$. This proves the tests at 3 and 6.

Let $a\ge2$ and $r=2^{a-1}$. For $b=0$, the odd atom $V_r\equiv7\bmod8$ is nonsquare with no possible old prime. At $b=1$ the atom is $V_r^2-3 C^r\equiv6\bmod8$. Removing 2 leaves a nonsquare. The only possible old odd prime is 3, which would have rank $2^a$ dividing 2 or 4. Thus only 12 requires more work.

## A conic at 12

The only obstruction would be
$$
 A_{12}=P^4+4P^2 C+C^2=6y^2.
$$
Here $y$ is odd and reduction modulo 3 gives $C\equiv P^2\not\equiv0\bmod3$. Write $C=P^2+6h$ with $h$ odd and $(h,P)=1$. Then
$$
 y^2=P^4+6P^2h+6h^2,\qquad
 s=\frac{y-P^2}{h}=\frac{2u}{v}
$$
in lowest terms with $v>0$ odd. Solving gives
$$
 \frac{h}{P^2}=\frac{2(s-3)}{6-s^2}
              =\frac{v(2u-3v)}{3v^2-2u^2}.
$$
If $s^2<6$, this ratio is less than $-1/2$ since $4(3-s)-(6-s^2)=(s-2)^2+2>0$. This contradicts $D=5P^2+24h>0$. Therefore $d=2u^2-3v^2>0$. It is coprime to $v$ and its gcd with $2u-3v$ divides 3, since $2d\equiv3v^2\bmod(2u-3v)$. If $3\nmid u$ the reduced positive denominator is $d\equiv2\bmod3$. If $3\mid u$ it is $d/3\equiv-v^2\equiv2\bmod3$. Neither can equal $P^2$.

## At least two powers of three

Now $b\ge2$. Let $m=3^b$ and use odd lifts to define
$$
 H_*(x)=f_m(x)+f_{m/3}(x),\qquad 3\nmid x.
$$
This bit is even under negation, with $H_*(1)=0$ and $H_*(5)=1$. Indeed by F II §1 and L §6, $f_{3^j}(5)=f_5(3^j)+1$ for $j\ge1$, and $f_5$ is the Legendre bit. The two layers have equal valuations at two and the atom is odd.

For $a=0$ use $V_{2t}$ with $3\nmid t$. The corrections in (2) cancel, so the product has bit $H_*(4t)$ by F VI (7). This excludes a square. An old 3 would require $3\mid D$, giving $V_{2t}\equiv2(P/2)^{2t}\equiv2\bmod3$, again a constant character.

For $a=1$ use $T_t$ with $t$ positive odd and coprime to $3P$. The factors $o(P)$ in the two denominators cancel since the test is a unit there. The corrections in (1) cancel and the bit is $H_*(t)$, excluding a square. An old 3 has rank 2, so $3\mid P$ and the numerator is $t C^{(t-1)/2}\bmod3$. If $C\equiv-1\bmod3$, change $t\bmod4$ holding $t\bmod m$ fixed. If $C\equiv1\bmod3$, negate $t$ modulo $m$. In both cases the character changes while $H_*$ is unchanged. CRT provides the required lifts.

For $a\ge2$, write $i=r3^{b-1}$. If 3 divides $A_N=V_i^2-3 C^i$, then $3\mid V_i$ and $A_N/3\equiv-1\bmod3$, excluding three times a square. For a square, (3) with numerator $U_{rt}$ at odd $3\nmid t$ and F VI (8) on the two layers give $H_*(t)=H_*(2t)$. But 2 generates the units modulo $3^b$ since $v_3(4^{3^j}-1)=j+1$ by induction. This contradicts the two distinct values above.

# 8. Square products of distinct terms

For $U$, every finite subset of positive indices giving a square product must be contained in
$$
 \{1,2,3,5,6,10\}.
$$
Indeed, take the largest included index outside this set. A new prime of odd multiplicity there cannot divide a smaller term. Its rank divides neither 6 nor 10, so it cannot divide any of the six displayed terms either. At rank 5 the witness is odd and has exactly the same valuation at 10 by $U_{10}=U_5 V_5$ and $V_5^2-DU_5^2=4Q^5$. Thus 5 and 10 must enter together or both be absent. Since $U_1=1$ and $U_5 U_{10}=U_5^2 V_5$, just 16 square tests on subproducts of $P,U_3,U_6,V_5$ suffice.

For $V$, applying the same argument to witnesses at $2j$ reduces the possible indices to $1,3,5$. The valuation at 2 excludes $V_3$. The product $V_1 V_5=P^2 A_{10}$ cannot be square because the single-prime test in Section 5 excludes a square atom even at 10. Consequently the only possible nonempty square products are the singleton $V_1$ when $P$ is square, or the singleton $V_5$ when $P=5x^2$ and $A_{10}=5y^2$. Indeed any common prime of $P$ and $A_{10}$ must be 5, and if $5\mid P$ then $v_5(A_{10})=1$. The second possibility is realized at $(5,19)$.


# 9. Computational checks and scope

The accompanying scripts use exact integer arithmetic. The local comparisons (1), (2), (3) were tested in 39,935, 99,756 and 149,634 instances respectively. The product tests covered 4,285 cases including 396 nonunit positions. A separate direct search removed all previously occurring primes by repeated gcds and checked the remaining integer for squareness. It tested 1,690,078 terms of 9,761 sequences. There were 197 failures at 3, 52 at 6, two at 10 and none elsewhere. These counts use the first-appearance definition in Section 1.

These experiments check examples. They do not certify the general proof. In particular the transferred arguments in Sections 5 and 6 should be checked against F and L before relying on this classification. Even coefficients and nonpositive discriminants are outside the statement.
