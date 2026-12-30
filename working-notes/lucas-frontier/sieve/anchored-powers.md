# Recovering a third or sixth at two prime powers

**Proof draft for independent review.** Let $P,Q$ be odd coprime integers with $P^2<4Q$ and nontorsion characteristic-root ratio. Write $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Take primes and exponents
$$
 p\ge7,\quad q>\max(73,6p),\quad q\not\equiv\pm1\pmod p,\qquad
 N=p^a q^b,\quad a,b\ge1.
$$
For $T=q^b$ and, **only if $a>1$**, for $T=p^a$, require one of the following two tests. Put $h=\varphi(T)/2$.

1. $h$ is odd and some power of 2 is $-1\bmod h$.
2. On the opposite pairs of units modulo $T$, the signs of the real cyclotomic units span the space of binary functions. It suffices that the translated signs of the sine unit for one odd primitive root span it.

If $N>4\pi Q$, there is a prime outside $P^2-4Q$ dividing $U_n$ to odd order at its first occurrence, for each of $n=N,2N$.

**All powers of two.** Under the additional assumptions $q\equiv3\pmod4$ and $2\in\pm\langle p\rangle\bmod q$, the same conclusion holds at every $n=2^c N$, $c\ge2$, with $n>24\pi Q$. The bound here uses the full index.

For example $p=19$, $q=163$ work for **every** pair of exponents, with no growing signature computation. For $t=19,163$ the number $(t-1)/2$ is $9,81$ respectively. Modulo each of these powers of three, and modulo $t$, the order of 2 is twice an odd number (use $t\equiv3\bmod8$). Lifting from $t$ to higher powers multiplies the order by an odd number. Thus a common odd exponent gives $-1$ on both coprime factors of $h$. Also 19 has order 162 modulo 163, so the additional assumptions hold.

**Idea.** With both coefficients odd, a missing witness would identify the signs of two prefixes after projection. Their difference is an interval anchored at one third or one sixth. At the larger prime we use three even moments to rule out the possibility that moving the interval across its anchor could mimic multiplication by the smaller prime. At all higher powers just the second moment is needed. Finally the two projections must use the same reflection.

![The same anchor is read after deleting the multiples of the other prime](anchored-powers.svg)

## 1. From a missing witness to equal sets

Use [the odd coefficient calculation](coefficient-signs.md#1-arithmetic-and-the-projected-prefix). Write $x=\arccos(|P|/(2\sqrt Q))/\pi$. For $n=N,2N$ respectively put
$$
 \tau=x,1/2-x,\qquad \epsilon\equiv-Q,Q\pmod4,
$$
taking $\epsilon\in\{1,-1\}$. Put $d=6$ if $\epsilon=1$ and $d=3$ otherwise. The signs, up to complement, of
$$
 Z=\frac{P^2-2Q\mp Q\xi}{-1+\epsilon\xi},\qquad
 \xi=\zeta_N+\zeta_N^{-1},
$$
in the real field of conductor $N$ are the binary difference of the prefixes through
$$
                 K=\lfloor N\tau\rfloor,\qquad R=\lfloor N/d\rfloor.
$$
Here minus in the numerator is for $N$. If a witness is absent, all odd-place valuations of $Z$ are even. Indeed the reference has no odd divisor since the reduced order could only divide 6, whereas at least one of $p,q$ survives reduction. The only possible old prime for the numerator is $q$, requiring $p^a\mid q\pm1$, excluded. At two $Z$ is a unit congruent to one modulo four.

Take the norm of $Z$ down to the real field of conductor $T$ or any positive prime-power divisor of $T$ greater than one. These same valuation and dyadic properties hold. Its binary sign vector $Y$ has zero overlap with all its multiplicative translates, and is orthogonal to all unit signatures by Hilbert reciprocity as in [zero lifts](zero-lifts.md#1-the-sign-law). The second test at $T$ gives $Y=0$. So does the first: in the binary cyclic group algebra of order $h$, $YY^*=0$, with star inversion. Under that test $Y^*=Y^{2^j}$ for some $j$, and $X^h-1$ is squarefree. Thus $Y=0$. Projection gives vanishing at every lower power.

Write $T=t^i$, with other prime $r$, and let $f_j$ select opposite pairs of units represented by $1,\dots,j$. Fold integers by
$$
 L_T(k)=\min(k\bmod T,T-1-(k\bmod T)).
$$
Each full block of length $T$ counts both opposite residues, and a long last block folds by reflection. Removing the multiples of $r$ subtracts a second such count, after scaling by $r$. A complement contributes zero since the relative degree is even. At every tested or lower power this yields
$$
 f_D+f_s=r(f_J+f_s),\qquad
 D=L_T(K),\quad J=L_T(\lfloor K/r\rfloor),\quad s=\lfloor T/d\rfloor. \tag{1}
$$
Here $r$ sends a set to its multiplicative image. Both reference lengths fold to $s$ because the remaining multipliers of $T$ in $N$ and $N/r$ are $\pm1\bmod d$. Equation (1) is equality of sets, since a binary difference of nested prefixes is precisely the intervening interval on the unit pairs.

## 2. The first digit at $q$

Take $T=q$, $r=p$. There are no holes, so $|D-s|=|J-s|=w$. Suppose $w>0$. In the computations below $s+1/2\equiv z/6\pmod q$ with $z=\pm1$ for thirds and $z=\pm2$ for sixths. Define the average moments
$$
 A_j(w)=\frac{S_{2j}(s+w)-S_{2j}(s)}{w},\qquad
 S_k(v)=\sum_{u=1}^v u^k
$$
using the power-sum polynomials and substituting $s=z/6-1/2$. The opposite interval gives $A_j(-w)$. Changing $z$ to $-z$ interchanges these polynomials since $S_{2j}(-1-v)=-S_{2j}(v)$.

If both intervals are on the same side, their moments of orders 2 and 6 must vanish unless $p^2=1$ or $p^6=1$ respectively modulo $q$. The former is impossible. To handle $p^6=1$, use order 4 instead of 6 if necessary. The following resultant check gives that $A_1$ has no common root with either $A_2$ or $A_3$ modulo $q$.

If the intervals are on opposite sides, the two polynomials
$$
 B_j=A_j(w)A_1(-w)^j-A_j(-w)A_1(w)^j,\qquad j=2,3
$$
must vanish, by (1) and multiplication of the moments by $p^{2j}$. The [exact polynomial check](audit_anchored_powers.py) gives, up to nonzero rational factors,
$$
 \gcd(B_2,B_3)= w(w^2-1)\cdot
 \begin{cases}36w^2-1 & |z|=1,\\ 1&|z|=2.\end{cases}
$$
After removing the displayed factors the resultant is a unit modulo every prime above 73. These checks use $S_2(v)=v(v+1)(2v+1)/6$, $S_4=S_2(3v^2+3v-1)/5$ and $S_6=S_2(3v^4+6v^3-3v+1)/7$.

Since $0<w<q/2$ the possibilities are $w=1$ or $6w=\pm1\bmod q$ for thirds. At $w=1$ the singleton ratio is $(s+1)/s$ or its inverse up to sign, giving $p\equiv\pm2^{\pm1}$ or $\pm5^{\pm1}$. At $6w=\pm1$, substituting in $A_1=(6w^2+3zw-1)/18$ for $|z|=1$ gives ratio $4$ or $1/4$ for the second moments. All possibilities contradict $q>6p$. Thus $D=J=s$.

## 3. No new ambiguity at higher powers

Suppose $t\ge7$, $r\not\equiv\pm1\pmod t$, and both folds at $t$ equal $s_1=\lfloor t/d\rfloor$. At $T=t^i$, each of $D,J,s$ reduces modulo $t$ to either $s_1$ or $t-1-s_1$. The number of units through $u$ is $u-\lfloor u/t\rfloor$, congruent to $u\bmod t$ modulo $t-1$. In particular none of $D,J,s$ is divisible by $t$.

When both intervals lie on the same side, equality of unit counts forces $D=J$ since their endpoints are units. If $D\not\equiv s\pmod t$, the difference of second-moment sums is
$$
        S_2(D)-S_2(s)\equiv -2S_2(s)\ne0\pmod t,
$$
because $s\not\equiv0,-1,-1/2$. Multiples of $t$ cannot affect this calculation. This contradicts invariance under $r$, since $r^2\ne1\bmod t$.

On opposite sides, equal counts imply that both endpoints reduce to $s\bmod t$. Indeed one or two mismatches would give $t-1\mid t-1-2s_1$ or $t-1\mid2(t-1-2s_1)$, impossible since $0<s_1<(t-1)/2$ and $4s_1\ne t-1$ for $t\ge7$, $d=3,6$. Both lengths are now multiples of $t$, so equal unit counts give equal lengths.

We are left on either side with a common length $w$ divisible by $t$. If nonzero let $v=v_t(w)<i$. In the upper or lower interval the sum of squares on units satisfies
$$
           \sum u^2\equiv w S_2'(s)\pmod{t^{v+1}}.
$$
This is the linear term of the power sum. The omitted squares contribute $t^2$ times the sum of squares over $w/t$ successive integers, divisible by $t^{v+1}$ by the polynomial formula. But $S_2'(s)=(s+1/2)^2-1/12$ is $-1/18$ or $1/36$ modulo $t$, a unit. So (1) would require $r^2=1\bmod t$, again impossible. Hence $D=J=s$.

## 4. The two reflections agree

Applying §§2–3 at $q^b$ gives
$$
 K\equiv R\ \text{or}\ -1-R,\qquad
 \lfloor K/p\rfloor\equiv\lfloor R/p\rfloor\ \text{or}\ -1-\lfloor R/p\rfloor\pmod{q^b}.
$$
Replace $K$ by $N-1-K$ throughout this last step if needed to obtain $K\equiv R\bmod q^b$. This preserves both folded lengths at every divisor under consideration.

Let $w=N\bmod d$, $v=(N/p)\bmod d$, $u=K\bmod p$. In the second alternative for $\lfloor K/p\rfloor$, multiplying by $dp$ gives
$$
                  du\equiv p(d-v)-w\pmod{q^b}.
$$
Both sides belong to $[0,6p)$, so they must be equal. Reducing modulo $d$ gives $0\equiv-2w$, impossible. The first alternative therefore holds, and $u=R\bmod p$ by size. In particular $K\equiv R\pmod{p q^b}$.

If $a>1$, apply (1) at $p$. Now $D=s$, so $J=s$. Section 3 at $p^a$ gives $K\equiv R$ or $-1-R\bmod p^a$. Only the first agrees modulo $p$, since $d(2R+1)\equiv d-2w\ne0\bmod p$. This proves $K=R$ by the Chinese remainder theorem and $0\le K,R<N$.

In the original orientation both cutoffs are below $N/2$. The reflection $N-1-R$ is above $N/2$, so $\lfloor N\tau\rfloor=R$. Thus $|\tau-1/d|<1/N$. But $4Q\cos^2(\pi\tau)$ is $P^2$ or $4Q-P^2$, and $4Q\cos^2(\pi/d)$ is $Q$ or $3Q$. These integers differ since equality would imply a torsion root ratio. The derivative bound $4\pi Q$ now contradicts $N>4\pi Q$.

**Relaxing the size hypothesis.** With $q>73$ and the other assumptions unchanged, it suffices that $q>p$, $q^b>5p/2$ and $p\not\equiv\pm2^{\pm1},\pm5^{\pm1}\bmod q$. The latter exclusions are precisely what §2 used. For §4 the integer $du-p(d-v)+w$ has absolute value less than $p\max(v,d-v)$ since $0\le u\le p-1$ and $1\le w<d$. For $d=3$ this is at most $2p$, and for $d=6$ the integer is even with absolute value below $5p$. As it is a multiple of the odd $q^b$, it must vanish in both cases. In particular the size test on $q^b$ is automatic for $b\ge2$.

## 5. Lifting the sign choice through powers of two

Assume $q\equiv3\bmod4$ and $2\in\pm\langle p\rangle\bmod q$. For $n=2^c N$, $c\ge1$, we prove that failure forces equality of the two prefixes on units at conductor $n$, with cutoffs $nx$ and $n/d_0$, where $d_0=3$ for $Q\equiv1\bmod4$ and 6 otherwise. This is before imposing any size bound on $Q$. At $2N$ it follows from §4 by $j=N-2y$ on the odd representatives, which exchanges the two rational anchors.

For $c\ge2$ put $M=n/2$. Failure [descends by sampling](index-reduction.md#what-changes-under-sampling) to $M$ with coefficients $P^2-2Q,Q^2$. Both remain odd and coprime. The new angle is $y=\lVert 2x\rVert$, with double bars denoting distance to the nearest integer. By induction the prefix on units through $My$ equals that through $M/3$. Since $nx=My$ or $M-My$, and $M/2$ is a nonunit, reflection gives the desired prefix at $n$ or the other one of the two anchors $n/6,n/3$.

To exclude the wrong choice, use $Z$ at conductor $n$ with numerator $P^2-2Q-Q\xi_n$ and denominator $-1+\epsilon\xi_n$, where $\epsilon\equiv-Q\bmod4$ and $\xi_n=\zeta_n+\zeta_n^{-1}$. The valuation argument of §1 still applies, as reduction at two retains odd order $N$. Its signs, up to complement, would be the interval $n/6<j<n/3$ on unit representatives. This is pulled up from the suffix $M/3<j<M/2$ on unit pairs modulo $M$, since the two lifts $j,M-j$ agree.

As in [the quarter descent](zero-lifts.md#3-lifting-at-two), use
$$
 E_u(Z')=(Z')^{(1-u)/2}(1-(Z')^u)/(1-Z'),\qquad
 Z'=\zeta_n^{B},\qquad B=N/q,
$$
with $u\equiv1\bmod4$ positive and prime to $q$. The unit has even signature weight since the relative degree omitting $p$ is even. Its norm to conductor $M$ is $E_u(\zeta_M^B)$, by multiplying at opposite arguments. Thus the suffix pairs trivially with these signs and their translates. So does its complementary prefix, again by the even relative degree. Sum translations over the kernel from conductor $M/B$ to $q$, choosing one lift for each automorphism. The resulting signature is pulled up from $q$. It is the sign of
$$
                 E_u(\zeta_q)/E_u(\zeta_q^{1/2}),
$$
with the half exponent taken modulo $q$. Indeed repeated doubling norms reduce to conductor $2q$ and substituting $\zeta_{2q}=-\zeta_q^{1/2}$ gives the quotient. Translated versions are all available.

Write $T_a f(z)=f(z/a)$ on the pairs at $q$ and $s=\lfloor q/3\rfloor$. Deleting the multiples of 2 and $p$ projects the prefix at $M/3$ to $(1+T_2)(1+T_p)f_s$, since each remaining cofactor of $q$ is prime to three. Transposing the half argument shows that
$$
                   (1+T_2)^2(1+T_p)f_s
$$
is orthogonal to all translated sine signatures. Here a translation of the whole word is harmless. In particular take the signature of 3 (choose $u\equiv3\bmod 2q$ by CRT). Put
$$
 P_s(a)=\sum_{j=1}^s [q<3(aj\bmod q)<2q]\bmod2.
$$
Then $P_s(a)+P_s(4a)$ is invariant under multiplication by $p$, hence by 2. Summing over a doubling orbit gives zero. Each orbit on opposite pairs has odd length, so $P_s(a)=P_s(4a)$ and hence $P_s(a)=P_s(2a)$. This contradicts [dyadic detection](dyadic.md#the-interval-theorem).

This proves the sign claim. Among three consecutive odd numbers at most two can be lost to $p,q$. Thus there is a unit within six on each side of $n/d_0$. Prefix equality implies $|x-1/d_0|<6/n$, contradicting $n>24\pi Q$ as in §4.

The conclusion does not cover arbitrary prime pairs or real roots. The [audit](audit_anchored_powers.py) verifies the resultant calculations and tests the set and orientation steps. There is no end-to-end Lean check. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and computation.
