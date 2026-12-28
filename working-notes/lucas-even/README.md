# Even Lucas parameters on the Pell conic

**Research draft.** This note transfers a collection of quadratic sign tests from the [Pell manuscript](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/pell/main.tex) (PS). The sign obstructions there require independent review. We isolate the dependencies below. The new transfer and the local residue certificate can be checked separately. The [Lean checks](../lean/README.md) include the §5 residue argument. The full proof awaits review and we make no priority claim. Astra 6.3 was used extensively in the underlying work. ChatGPT and Codex assisted with this extension and its checks.

**Later development.** The [nine-family draft](../nine/nine.pdf) treats every index left by assertion A below. If both arguments hold, the only failures above two on the whole conic are 7 and 30 in the classical Pell sequence. The dependence on the earlier sign obstructions remains.

## Proposed result

Take positive coprime integers $t,H$ with $t^2+H^2=2s^2$, $s>0$. All three integers are odd. Set

$$
 U_0=0,\qquad U_1=1,\qquad U_{j+2}=2tU_{j+1}+H^2U_j.
$$

A **witness** at $N$ is an odd prime outside the discriminant $8s^2$ which divides $U_N$ to odd multiplicity and divides no earlier positive-index term. This is stricter than allowing a discriminant prime at its first occurrence.

**A.** Subject to the PS sign obstructions, every $N>2$ has a witness except possibly

$$
 2^a\ (a\ge4,\ 5\mid s),\quad 7\ (13\nmid s),\quad 30\cdot3^i5^j
 \qquad(i,j\ge0).
$$

**B.** Under the same inputs, **every** $N>2$ has a witness when $5\nmid s$, $13\mid s$ and $t/H\equiv\pm76\bmod257$. This includes the infinite progression

$$
\begin{aligned}
 u&>0,\quad u\equiv3\pmod {33410},\\
 t&=|u^2-4u-4|,\quad H=u^2+4u-4,\quad s=u^2+4 .
\end{aligned}
$$

For example, $u=3$ gives $(t,H,s)=(7,17,13)$ and the recurrence $U_{j+2}=14U_{j+1}+289U_j$. Every nonempty product of distinct terms of index at least two is nonsquare, by taking the largest index and using $v_2(U_2)=1$ if that index is two. The companion $V_n=U_{2n}/U_n$ has a new odd prime to odd multiplicity for every $n>1$, since a witness at $2n$ is absent from all $U_{2j}$ with $1\le j<n$.

The issue is that after dividing the roots by $H$ we obtain units at two but elements with poles at primes dividing $H$. The poles change individual signs. They cancel in exactly the products needed below.

![Each multiplication by 3 or 5 moves one step on a cycle of eight residues.](cycle.svg)

## 1. A transfer of individual signs

Let $F=\mathbb Q(\sqrt2)$, $K=F(i)$, $\zeta=(1+i)/\sqrt2$, $\pi=1-\zeta$, and $\alpha_0=1+\sqrt2$. Choose signed versions $t',s'$ of $t,s$ independently, putting

$$
 x=t'/H\equiv1\bmod8,\quad s'/H\equiv1\bmod4,\quad
 \lambda=s'/H\bmod8\in\{1,5\},\quad
 \alpha=x+(s'/H)\sqrt2,\quad \beta=-1/\alpha.
$$

The first choice is possible because $(t/H)^2\equiv1\bmod16$. Then $\alpha\equiv\alpha_0^\lambda\bmod8$, using $\alpha_0^5=41+29\sqrt2$. These congruences are local at two.

For $V=(u,v), W=(w,d)$ of odd determinant $\delta=ud-wv$, let $B(V)=\alpha^u-\zeta^v$. Define $S_\alpha(V,W)$ as the quadratic residue character of $B(V)$ at the prime ideals of $K$ outside $2H$ dividing $B(W)$, multiplied with their valuations as exponents. At such primes $\alpha$ is a unit, and simultaneous vanishing would give $\zeta^\delta=1$, impossible in odd characteristic. Neither binomial is zero since $\alpha$ is real of absolute value different from one and a row with zero first entry has odd second entry. Write $S_0$ for the PS sign using $\alpha_0$ and **all** odd primes.

Each $\ell\mid H$ splits in $F$, since $t^2\equiv2s^2\bmod\ell$ and $t,s$ are units there. Define

$$
 \chi_H=\prod_{\ell\mid H}
 \left(\frac{2+r_\ell}{\ell}\right)^{v_\ell(H)},\qquad
 r_\ell^2\equiv2\bmod\ell .
$$

The choice of root is immaterial since $(2+r_\ell)(2-r_\ell)\equiv2$. With brackets denoting indicators, the transfer is

$$
 S_\alpha(V,W)=\chi_H^{[w\ne0]}
 (-1)^{[\lambda=5][d\ {\rm even},\ d\not\equiv2\delta\bmod8]}
 S_0(V,W).
 \tag{1}
$$

**Proof.** First compare with $S_0((\lambda u,v),(\lambda w,d))$. By PS §2.1 the dyadic valuation of each comparison binomial is at most three with $v_\pi(2)=4$. Its difference from the original binomial has valuation at least twelve, including for negative powers. The quotient is square locally by Hensel's lemma since $12-3>8$. Thus the dyadic Hilbert symbols agree.

At the two places of $F$ above $\ell\mid H$ the valuations of $\alpha$ are $e,-e$ with $e=v_\ell(H)$, from $\alpha\beta=-1$, $\alpha+\beta=2t'/H$ and conjugacy. The extension to $K$ is unramified there. If $w\ne0$, $B(W)$ reduces to $-\zeta^d$ where $\alpha^w$ has positive valuation and is $\alpha^w$ times a unit reducing to one at the opposite place.

We compute the product of the tame Hilbert symbols $(B(V),B(W))$ above $\ell$. In $K$ the sign $-1$ is square. The product of the quadratic characters of a unit over the places above a fixed $F$-place equals the residue character of its relative norm, by the finite-field norm formula, also in the split case.

* If $u,w$ are nonzero of the same sign, either both entries are units or their square classes are powers of the same element $\alpha$. The pairing is trivial since $-1$ is square.
* For opposite signs, the unit paired with a pole reduces to a signed power of $\zeta$, of norm one. The product is again trivial. This reasoning also gives trivial product for the fixed unit $\zeta$ paired with any $B(W)$.
* If $u=0$, both $v,w$ are odd. At the pole the unit $1-\zeta^v$ has norm $2\pm\sqrt2$. The resulting character occurs to exponent $e|w|$, giving the factor in $\chi_H$. The case $w=0$ follows by symmetry.

For the PS binomials these places are already included in the odd-prime signs. The Hilbert product formula, with all infinite places complex, therefore gives the following rules for the quotient $R(V,W)$ of the two signs being compared.

$$
 R(V,W)R(W,V)=\chi_H^{[u=0]+[w=0]},\qquad
 R(V+bW,W)=R(V,W)\quad(b\in\mathbb Z).
$$

Indeed adding $bW$ multiplies the numerator modulo each denominator prime by $\zeta^{bd}$. Its character agrees in both computations by the fixed-unit calculation and dyadic comparison. For $w=0$ both signs are one, since $1-\zeta^d$ has only dyadic support. The Euclidean algorithm on the first column now determines $R$ uniquely. The function $\chi_H^{[w\ne0]}$ satisfies all three rules. Applying PS Lemma 2 (scaling) to the comparison sign proves (1).


## 2. What failure of a witness implies

Put $N=2^a M$, $M$ odd. For now take $M>1$, $n=\operatorname{rad}(M)$, $w=M/n$, $k=\omega(n)$. Define

$$
 A_N=\prod_{d\mid N} U_{N/d}^{\mu(d)},\qquad
 P_j=\frac{\alpha^j-\beta^j}{\alpha-\beta},\qquad
 X_j=\frac{\alpha^j+\beta^j}{2}.
$$

Here $A_N$ is a positive integer by the homogeneous cyclotomic factorization at the original roots $t\pm s\sqrt2$. It divides $U_N$ and shares its valuation at a new prime. No prime of $H$ divides $U_N$ by the recurrence. Since $P_j$ is odd at odd positive indices and $X_j$ is always odd locally at two (use the recurrence with coefficients $2x,1$), doubling gives $v_2(U_N)=a$. Hence $A_N$ is odd by Möbius inversion.

For any odd prime $q\mid A_N$ outside $s$, put $r=N/q^{v_q(N)}$. Reduction of $\Phi_N$ modulo $q$ gives $\Phi_r^{\varphi(q^{v_q(N)})}$, so $\rho=\alpha/\beta$ has order $r$. This is the first index at which $q$ occurs. The sign choices can only invert the original ratio. Frobenius gives $r\mid q\pm1$. Therefore an old prime must be the largest prime divisor of $N$. For $q\mid s$ the roots coincide, so $q\mid A_N$ requires $r=1$ by the same reduction at ratio one. Thus failure implies

* (I) $A_N$ is square, or
* (II) $q A_N$ is square for the largest odd prime $q\mid N$, with order $r$ as above (possibly one).

At every odd place outside $H$ the parity of $v(A_N)$ equals that of the valuation of

$$
 \prod_{m\mid n}Y_m,\qquad
 Y_m=\begin{cases}P_{wm}&a=0,\\X_{2^{a-1}wm}&a\ge1.\end{cases}
$$

Indeed Möbius inversion uses these factors with exponents $\mu(n/m)$, up to $H^{\varphi(N)}$ and signs, by $U_{2j}/U_j=\pm2H^j X_j$. The powers of two cancel. Odd-index $P_j$ do not change on negating $t$ and the signs from odd-index traces cancel across the even number of factors.

If $k\ge2$ or $a\ge2$, then $A_N\equiv1\bmod8$. For odd $j=1,3,5,7\bmod8$ the patterns $P_j=1,5,5,1$ and $X_j=1,7,1,7$ modulo eight are multiplicative, by $x\equiv1\bmod8$ and the recurrence. For $k\ge2$ each prime in $n$ occurs in an even number of divisors. For $a\ge2$ the trace residue is constant by doubling. Also $\varphi(N)$ is even. Hence in (II) we get $q\equiv1\bmod8$ and $2r\mid q-1$, since $\rho=-\alpha^2$ is then square in $\mathbb F_q$.

## 3. Obtaining the PS hypotheses

Write $D_j=\pm j\equiv1\bmod4$ for positive odd $j$. In the following rows set $j=D_{wm}$, $h=2^{a-2}$ for $a\ge2$, let $b$ range over all integers and $l$ over positive odd multiples of $w$.

| Case | $V_m$ | $W$ |
|---|---|---|
| $a=0$ | $(j,2)$ | $(8D_w b,1)$ |
| $a=1$ | $(j,0)$ | $(8D_w b,1)$ |
| $a=2$ | $(j,j)$ | $(8D_w b,1)$ |
| $a\ge3$ | $(hj,j)$ | $(D_l,2)$ |

Write $C(W)=\prod_{m\mid n} S_0(V_m,W)$. It also equals the product with $S_\alpha$ by (1), since each correction is constant over the even number of rows. In the last row $\delta=j(2h-D_l)\equiv-1\bmod4$.

At any odd place outside $H$ meeting the support of $\prod B(V_m)$, its valuation has the parity of $v(A_N)$. Here are the details, including the possible discriminant factors.

* At $a=0$, pair $\alpha^j-i$ with $\alpha^j+i$. Their product is $\alpha^j(\alpha-\beta)P_j$. The factor $\alpha-\beta$ occurs evenly. No place can meet both sides of the pairing, even at different $j,j'$, by raising $\alpha^j=i$ and $\alpha^{j'}=-i$ to $j',j$ and using $j,j'\equiv1\bmod4$.
* At $a=1$, the pair $\alpha^j\pm1$ has product $2\alpha^jX_j$. The same disjointness follows from oddness.
* For $a\ge2$, put $z=\alpha^h/\zeta$. Then $B(V_m)=-\zeta^j(1-z^j)$ and $1-z^{4j}=2\alpha^{2hj}X_{2hj}$. Where one $1-z^j$ vanishes, $z$ has odd order, so all complementary factors $(1+z^{j'})(1+z^{2j'})$ are units.

The signs from negative indices are immaterial for valuations. In (I) the reverse product $\prod S_\alpha(W,V_m)$ thus equals one. In (II) only places above $q$ can contribute. The product of the swap corrections is unchanged when $W$ is replaced by a congruent row modulo eight. This follows from §1 and PS dyadic locality, since at $H$ the possible change is the same in every row and cancels.

In (I) compare with $W_0=(0,1)$ for $a\le2$, giving $C(W)=1$. For $a\ge3$ we get $C(W)=C(W')$ for any congruent pair of allowed denominators. For $k\ge2$ we even have $C(W)=1$ there, since $j$ modulo eight takes values 1 and 5 each with even multiplicity, so all swap corrections pair off.

In (II) with $k=1$ and $a\le2$, the order $r=2^a$ divides four, so $\alpha^8=1$ in the residue fields over $q$. Comparison with $W_0$ again gives $C(W)=1$. In the remaining cases $q\equiv1\bmod8$. Compare $W=(u,d)$ with $W^*=(qu,d)$. Frobenius gives $B(W^*)\equiv B(W)^q$ over $q$, so the reverse products agree and $C(W)=C(W^*)$. Pair $m$ with $qm$ for $m\mid n/q$. PS scaling gives $S_0(V_{qm},W^*)=S_0(V_m,W)$. Also $S_0(V_m,W^*)=S_0(V_m,W)$ by PS §2.3 periodicity in $u$ with period eight times the absolute first coordinate of $V_m$. Indeed $m\mid r\mid q-1$ in the low rows, and $8hm\mid2r\mid q-1$ in the high row. Thus $C(W^*)=1$.

This is the sign conclusion of PS Proposition 3 in the required ranges. We use the following specific downstream implications, stopping before calculations of numerical Pell quotients.

| Hypothesis | PS calculation | Possibilities left |
|---|---|---|
| $k\ge2$, $a=0$ | §§2.4, 6, period nine and local obstruction | none |
| $k\ge2$, $a=1$ | §§7–8 through the period ten and two-prime tests, before §8.1 | $n=15$ |
| $k\ge2$, $a\ge2$ | §§7–8, doubling | none |
| $k=1$, $n=p$ | Appendix B, sign arguments alone | $(a,p)=(0,7),(1,3),(1,5),(2,3)$ |

These implications include the floor and nonvanishing inputs of PS §§3–5. The exclusion of (II) in the $R=1$ branch of PS §8 uses $q\equiv1\bmod8$, established above. For $k=1$ the Appendix B arguments use only the sign conclusions before treating the small primes individually, and for $a\ge3$ just the paired condition. In particular we do not assume a discriminant prime is absent. Restoring $M$ and allowing powers of two gives a preliminary list. We now shorten it without any PS inputs.


## 4. Elementary elimination of small radicals

In the five exceptional families containing an odd prime, (II) is impossible even for general coprime parameters on this conic. At $7^{i+1}$ it would require $7\mid s$, impossible since $-1$ is nonsquare modulo seven. At $6\cdot3^i,10\cdot5^i$ it requires rank two for 3 or 5, impossible since $2$ is nonsquare at either prime and thus neither can divide $t$. The other two families require $q\equiv1\bmod8$ but have largest prime 3 or 5.

For the remaining calculations choose positive $x=t/H$ without sign normalization. For $N=Lw$ with $L$ the first index in one of the five families and $w$ a product of the odd primes of $L$, we have

$$
 A_N/H^{\varphi(N)}=f_L(X_w).
$$

Indeed $\Phi_{Lw}(A,B)=\Phi_L(A^w,B^w)$ because every prime of $w$ divides $L$. The normalized roots raised to $w$ have sum $2X_w$ and product $-1$. Evaluating the homogeneous polynomials gives

$$
\begin{aligned}
 f_6(z)&=4z^2+3,\\
 f_7(z)&=64z^6+80z^4+24z^2+1,\\
 f_{10}(z)&=16z^4+20z^2+5,\\
 f_{12}(z)&=4(2z^2+1)^2-3,\\
 f_{30}(z)&=256z^8+448z^6+224z^4+32z^2+1 .
\end{aligned}
$$

The code verifies these polynomial identities by checking the cleared identities at 21 integers, more than their degree bound of 20.

Three families disappear for **every** parameter on the conic. We have $f_6(X_w)\equiv7\bmod8$. Moreover $t,H$ are units at three since 2 is nonsquare there. For $z=\pm1\bmod3$, $X_3(z)$ and $X_5(z)$ are again units by $X_3(1)=7$ and $X_5(1)=41$. Thus $f_{10}(X_{5^i})\equiv2\bmod3$ and $f_{12}(X_{3^i})\equiv-3\bmod9$. In each case (I) is impossible.

At $7^{i+1}$, reduce modulo 13. The prime does not divide $H$ since 2 is nonsquare modulo 13. Frobenius on $\mathbb F_{13^2}$ sends $\alpha$ to $\beta$, so $\alpha^{14}=-1$. If $i\ge1$, then $w=7^i$ satisfies $\alpha^{2w}=-1$. This also holds at $i=0$ if $13\mid s$, since then $\alpha=\beta$ in the residue field. Thus $X_w=\alpha^w$ and $X_w^2=-1$, so $f_7(X_w)=-7=6\bmod13$ is nonsquare.

For $a\ge2$ we have $A_{2^a}/2=H^{2^{a-1}}X_{2^{a-1}}$, an odd integer. Every odd prime dividing it is new and outside the discriminant by the order argument. At $a=2$ we have $X_2=2x^2+1\equiv3\bmod8$. At $a=3$ we have $X_4=2X_2^2-1\equiv2\bmod3$ since $X_2\equiv0\bmod3$. When $5\nmid s$, both $t,H$ are units at five (2 is nonsquare there) and $x^2=1\bmod5$ since $x^2=-1$ would force $5\mid s$. Therefore $X_2=3\bmod5$, and subsequent doublings $z\mapsto2z^2-1$ give 2 modulo five forever. Both 3 and 2 are nonsquares modulo five. These tests finish A.

## 5. Removing every exception for the progression

For the progression in B, $t^2+H^2=2s^2$ by expansion. The unsigned polynomials $u^2\pm4u-4$ differ by $8u$ and have no common odd prime divisor as $u$ is odd. Their residues, up to the sign in $t$, agree at $5,13,257$ with the values at $u=3$ since $33410=2\cdot5\cdot13\cdot257$. This proves the three congruence conditions.

For every pair satisfying these conditions only $N=30w$ with $w=3^i5^j$ remains. Start at $x=\pm76$ modulo 257 and close under $z\mapsto X_p(z)$ for $p=3,5$. Here $X_0(z)=1$, $X_1(z)=z$, $X_{j+2}(z)=2zX_{j+1}(z)+X_j(z)$. Composition at odd indices multiplies indices. The eight-element set below contains both starting points and is closed under both maps. Its image under $f_{30}$ consists of nonsquares.

| Modulus | Closed set | Output residues |
|---|---|---|
| 257 | 15, 51, 52, 76, 181, 205, 206, 242 | 101, 106, 149, 154 |

This rules out (I) and finishes B. **The treatment of the six preliminary families in §§4–5 is independent of PS.**

## 6. Reproduction and limitations

Run these commands with standard Python 3.10 or later and assertions enabled.

```sh
python3 check.py
python3 signs.py
```

* [check.py](check.py) verifies the finite residue certificate and separately removes all old factors by repeated gcd computations at the maximal proper divisors of each index. This suffices since a prime's first index divides every index where it occurs, also for 2 and discriminant primes. The [output](check.txt) checks the first four progression parameters through 160 and all 89 coprime conic pairs with $t,H<350$ through 160. The only failures observed for ordinary new primes were at 7 and 30. The check also repeats the test after removing factors of the discriminant, with the same outcome.
* [signs.py](signs.py) tests (1) directly at 12,224 row pairs over five signed parameter choices, including nonsquare $H$ and both dyadic classes. It factors integer norms and evaluates the characters in finite fields of degree one or two. At fixed odd residue characteristic outside $H$, all denominator places in the support have the same valuation. Indeed after transporting to one place, each conjugate binomial is a unit times $\alpha^w-\zeta^j$ for some $j$, using $\beta=-1/\alpha$. At most one $j$ modulo eight gives vanishing. See the [output](signs.txt).

The progression is sufficient and makes no claim of optimality. The general conic leaves the displayed families unresolved. The argument gives no classification of other even parameters, including $4\mid P$, or of arbitrary nonsquare $C$ in the recurrence with coefficients $(P,C)$.
