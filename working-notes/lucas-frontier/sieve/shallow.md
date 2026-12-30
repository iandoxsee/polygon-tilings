# Powers of two at the shallow center

**Proof draft.** For every prime $p\ge17$, put $K=\mathbb Q(\zeta_p+\zeta_p^{-1})$, $\eta_i=\zeta_p^i+\zeta_p^{-i}$. We prove a statement without any splitting or class number hypothesis.

**Ratio obstruction.** If $z$ is rational and $v_2(1/z)=2$, the numbers $z-\eta_i$ for $1\le i\le(p-1)/2$ cannot all be in the same square class in $K$.

For the [Lucas recurrence and assumptions](one-unit.md), this gives a witness at $p$ and $2p$ when $4\parallel Q$ under either of the following conditions.

* The circular units have full binary digit rank, for either sign of the discriminant.
* The joint digit and sign rank is full and $d>(k+1)2^{k+1}$, where $d=(p-1)/2$ and $k$ is the digit rank deficiency, for either sign of the discriminant.
* The ordinary class number of $K$ is odd and the roots are real.

Indeed put $s=1,-1$ respectively, $z=s(P^2/Q-2)$ and $D_i=sQ(z-\eta_i)$. At failure the ratios $D_i/D_1$ have even valuations everywhere by [the prime norm argument](half.md#the-field-and-the-initial-test), and zero digit since $D_i\equiv1\bmod4$. Full digit rank suffices. For the third condition, when $|z|>2$ the ratios are totally positive. A dyadic unit of zero digit is square modulo four (apply inverse Frobenius in the digit definition). Thus adjoining the square root of such a ratio gives an everywhere unramified extension split at infinity. At two use the polynomial of $(1+\sqrt{v}/w)/2$ when $v\equiv w^2\bmod4$, which has unit discriminant. The ordinary Hilbert class field theorem excludes a quadratic extension when the class number is odd. Real roots give $|z|>2$.

For the second condition, adjust $D_1$ by $(\eta_1-2)^e$ as in [the short kernel argument](short-kernel.md), where $e$ is the parity at the prime over $p$. This has even valuations and zero digit. Its sign vector is a prefix or suffix in increasing index order and lies in a Galois-stable space of dimension $k$ by joint rank. Adjoin the constant vector and call the resulting space $V$. Its dimension is at most $r=k+1$. A nonconstant sign vector would give both a prefix of length $t$ and the complementary suffix in $V$, with $0<t<d$.

Each has at least $d/r$ nonzero entries. Indeed a basis selected from the multiplicative translates of either vector must cover all positions, since the whole group acts transitively. Thus $t,d-t>2^r$. Choose a multiple $2^r j$ in $(t,\min(2t,d)]$, possible by its length. Evaluating the suffix at $j,2j,\ldots,2^r j$ gives $r$ zeros followed by one. This contradicts Cayley–Hamilton for doubling on $V$, even when doubling has several cycles. The signs therefore agree, so all the ratios have zero sign and digit, making them squares by joint rank. This argument needs no bound on the number of places over two.

There is also a useful consequence for all coefficients. Under **both** inertness of two and full digit rank, [the deep case at infinity](one-unit.md) and [the moving quartet proof](gram.md) together with this result cover every index $2^a p^b$ with $a\ge2,b\ge1$. Indeed the stride $2^{a-1}p^{b-1}$ to base $2p$ is even. An even $Q$ becomes divisible by four and an odd $Q$ becomes one modulo eight. This does not remove the field hypotheses in the deep cases.

At depth two the first trace conditions are automatic, as [the moving quartet argument](gram.md#5-where-this-argument-stops) explains. We instead use the real signs of a half. A family of quartets indexed by $m=2^k$ probes one successive binary digit of a folded inverse at a time. If every probe survived, that inverse would have to halve repeatedly until its odd part was 3. We include the last probe, where the simple trace formula starts to fail, and count its correction.

![Folded inverses for 3511 and the final trace correction.](shallow.svg)

## 1. A test for each power

Write $d=(p-1)/2$, $\eta_i=\zeta_p^i+\zeta_p^{-i}$ and $B=\mathcal O_K/2$. Take $m=2^k$, $k\ge1$, $m<2p$. Use the four traces
$$
 (a,b,c,f)=(\eta_{m-1},\eta_m,\eta_{m+1},\eta_{3m}).
$$
Require $m,2m,4m\not\equiv\pm1\bmod p$. This ensures distinct nonzero indices modulo signs, and §3 checks it each time the test is used.

Suppose all $z-\eta_i$ have the same square class. The [untwisted quartic and cubic](half.md#the-curve-and-its-centers) give a point $A$ above $z$ and a center $C$ above infinity. In fact $A-C$ has a global half without any rank assumptions. Write $M_0=(f-b)(f-c)$, $r=(a-b)(f-c),\ t=(a-c)(f-b)$. Then $X=M_0(z-a)/(z-f)$ and
$$
 \frac{X(A)-e}{X(C)-e}=\frac{z-v}{z-f},\qquad (e,v)=(0,a),(r,b),(t,c).
$$
These are squares by hypothesis, so the Kummer map kills $A-C$. This is why splitting at two causes no difficulty here. Only one halving is needed.

Write $R,T$ for the reductions of $r,t$ and $S=a+b+c+f\bmod2$. Put $u=\eta_1\bmod2,\ v=u^m,\ q=v^2$. Then $S=v(u+q)$ is a unit since $2m\not\equiv\pm1$ and every reduction of $\zeta_p$ still has order $p$. Use the actual ordinate ratio of $A,C$ to define $b_0=(Y(A)/Y(C)-1)/2\bmod2$ at every dyadic place. As $S$ is a unit, both $b_0$ and $1+b_0$ are units by the equation below. No alignment of local signs is required.

By the [shallow descent](half.md#shallow-case-m2) a global half $H$ of $A-C$ has the following digit on its first coordinate
$$
 L(X(H))=\frac{R+T}{(1+b_0)^2}+i^2 D_r+j^2 D_t,\quad D_r=L(r),\quad D_t=L(t),
$$
where
$$
 b_0^2+b_0=S,\qquad i^2+i=R/(1+b_0)^2,\qquad j^2+j=T/(1+b_0)^2 .
$$

Use the unit $W=\eta_m E_{2m+1}$, with $E_{2m+1}=1+\sum_{i=1}^m\eta_i$. At embedding $j$ put $\theta=\pi j/p\in(0,\pi/2)$ and $\alpha=2m\theta$. The sign of $W$ is that of $\cos\alpha\sin(\alpha+\theta)$. If negative, $\sin\alpha$ has sign opposite to $\cos\alpha$, and $\cos(\alpha+\theta)$ has the sign of $\cos\alpha$. Hence $\sin(2\alpha+\theta)<0$. The products
$$
 r=-16\sin^2(\alpha-\theta)\sin\theta\sin(2\alpha+\theta),\qquad
 t=-16\sin^2\alpha\sin(2\theta)\sin(2\alpha)
$$
are then positive. Thus zero is the smallest root, and $X(H)$ is positive there. By [Hilbert reciprocity](one-unit.md#2-the-forced-zero),
$$
                  \operatorname{Tr}(\lambda L(X(H)))=0,\qquad \lambda=L(W).
$$

## 2. Eliminate the unknown binary choices

Let $A_i=u^{-2^i}$, and define
$$
 g=\sum_{i=0}^k A_i,\qquad h=A_0+A_{k+1}+\sum_{0\le i<j\le k}A_i A_j,\qquad
 Y=uv(g+h).
$$
The useful identities in $B$ are
$$
 g^2+g=\lambda D_r,\qquad h^2+h=\lambda D_t,\qquad
 Y^2+SY=(\lambda+g)R+(\lambda+h)T. \tag{1}
$$
First see their effect. Since the trace is unchanged by squaring, the terms in $i,j$ in the reciprocity equation give $g(i^2+i),h(j^2+j)$ inside the trace. Thus
$$
 0=\operatorname{Tr}\frac{Y^2+SY}{(1+b_0)^2}=\operatorname{Tr}Y.
$$
Indeed $S=b_0(1+b_0)$ and the square term can be replaced by $Y/(1+b_0)$.

To check (1), set $C=1+g$. We have $gC=1/u+1/q$, and
$$
 a=v(1+ug),\quad b=v,\quad c=v(1+uC),\quad f=v(1+q)\quad\bmod2.
$$
For example $1/u=s+s^2$ where $s=1/(1+\zeta_p)$ in the product of residue extensions. Thus $g=s+s^{2m}$, giving $a$ by substitution and $c=a+uv$. In particular $uE_{2m+1}=b+c$ gives $E_{2m+1}=vC$ modulo two. The digit $L(E_{2m+1})=v/(u E_{2m+1})$ follows by writing $\sigma E_{2m+1}/E_{2m+1}=\eta_{m+1/2}/\eta_{1/2}$ and telescoping the difference $\eta_{m+1/2}-\eta_{1/2}E_{2m+1}=-2\sum_{j=0}^{m-1}\eta_{j+1/2}$. Thus
$$
 \lambda=1/q+1/(uC)=g(qC+1)/(qC).
$$
Using $L(a-b)=b/(a+b)$ for differences of traces, and $q+uC=ug(qC+1)$, gives
$$
 D_r=\frac{q C^2}{qC+1},\quad D_t=C^2,\quad R=u^2 q g^2(qC+1),\quad T=uq^2 .
$$
The denominators are nonzero by distinctness of the traces. The first identity follows by multiplication. Squaring the pair sum in $h$ shifts its indices by one, giving $h^2+h=gC(C+1/q)=\lambda D_t$. Finally $R+T=u^2q C^2(1+qg)$ and $\lambda+g=g/(qC)$. Thus $u^2q\lambda(D_r+D_t)=(\lambda+g)(R+T)$, which is the third identity after adding $T(g+h)$.

## 3. Successive halving

Since $g+h=g^2+\sum_{i<j} A_i A_j$, we have
$$
 Y=\sum_{0\le i\le j\le k} u^{m+1-2^i-2^j}.
$$
The terms with $j=k$ sum to $ug$. The positive exponents in the remaining part are at most $m-1$. For $0<n<p$, the trace of $u^n$ is one exactly at powers of two by [the binary expansion argument](one-unit.md#3-a-universal-trace-contradiction). The only odd power of two here is $1$ at $i=j=k-1$. An even exponent requires $i=0<j$ and equals $m-2^j$, a power of two only for $j=k-1$. Thus the positive part has trace $[k=1]$ for $m<p$.

Let $l_i$ be the magnitude of the least absolute residue of $2^{-i-1}$ modulo $p$. The trace of $u A_i$ equals $l_i\bmod2$. Indeed
$$
 1/\eta_{1/2}=\sum_{1\le j\le d,\ j\ \mathrm{odd}}\eta_j
$$
in $B$ by multiplying through and telescoping, since the resulting half-odd indices run through all representatives modulo signs, possibly with an extra zero index. Apply the automorphism indexed by $2^{i+1}$ and pair with $\eta_1$ in the orthonormal trace basis. In particular $l_0=d$. For $2^k<p$, failure therefore gives
$$
                  [k=1]+\sum_{i=0}^k l_i=0\pmod2 .\tag{2}
$$

Each $l_{i+1}$ equals $l_i/2$ for $l_i$ even and $(p-l_i)/2$ otherwise. The test at $m=2$ is valid even at $p=17$, where it already contradicts (2) since $l_0=8,l_1=4$. For $p\ge19$ both $m=2,4$ are valid. Equation (2) at $k=1,2$ gives $p\equiv7,13\pmod{16}$ respectively as the two possible classes. In those classes $l_2=(p+1)/8,(3p+1)/8$ respectively is odd, and $l_3=(cp-1)/16$ with $c=7,5$ respectively. Every subsequent $m<p$ is admissible. Otherwise $2^e=jp\pm1$ for some $e\ge3$ with $2^e\le4m$ and $1\le j\le3$. For $e=3$ this is impossible by size, and for $e\ge4$ it contradicts $p\equiv7,13\bmod16$. Subtracting successive equations shows $l_i$ is even from $i=3$ through $i=K$, where $M=2^K$ is the largest power below $p$. Thus $4M\mid cp-1$.

Since $M<p<2M$, for $c=5$ we must have $5p-1=8M$. But $2^{K+3}\equiv-1\bmod 5$ requires $K+3=4t+2$ with $t\ge2$. Then
$$
 5p=2^{4t+2}+1=(2^{2t+1}-2^{t+1}+1)(2^{2t+1}+2^{t+1}+1)
$$
has two factors greater than five, impossible. For $c=7$ we have $7p-1=8M$ or $12M$. The former would make $-1$ a power of two modulo seven, which is impossible. Thus $7p-1=12M$, and $l_{K+1}=3$.

## 4. One power beyond the prime

Take $m=2M=2^k$. We have $p=(6m+1)/7$, hence $3\mid k$ and $k\ge6$. Here $6m\equiv-1\bmod p$, so $m,2m,4m\not\equiv\pm1\bmod p$ by $p>10$. The part $ug$ now has odd trace by (2) at $K$ and $l_{K+1}=3$. We show that the positive part still has even trace, contradicting (1) and reciprocity.

The exponents $n=m+1-2^i-2^j$ for $0\le i\le j<k$ are below $2p$. In the binary expansion proof of the power trace rule, the only correction comes from the pair of signed sums $p,-p$, which contributes a zero trace instead of one. The correction occurs exactly when $n\ge p$, $n-p$ is even and the bits of $(n-p)/2$ are a subset of the bits of $n$.

The pair $i=j=0$ contributes one correction since $n=m-1$ has all bits set. The pairs $i=0<j$ give even exponents. For $i,j\ge1$ put $a=i-1$, $b=j-1$, $B_0=2^a+2^b$, and
$$
 L_0=(m+1-p)/2=(m+6)/14=1+2^2+2^5+\cdots+2^{k-4}.
$$
We need $L_0\ge B_0$ and the bits of $L_0-B_0$ disjoint from $2(B_0-1)$, since $n=m-1-2(B_0-1)$.

* If $a=b$, bits $1$ through $a+1$ of $L_0-2^{a+1}$ must vanish. This requires $L_0\equiv1+2^{a+1}\bmod 2^{a+2}$, giving just $a=1$.
* If $a<b$, the forbidden bits are $1$ through $a$ and bit $b+1$. The low bits allow only $a=0,2$. For bit $b+1$ to vanish after subtracting $2^b$, bits $b,b+1$ of $L_0-2^a$ must differ. Each set bit at position $r>a$ of $L_0-2^a$ gives the two choices $b=r-1,r$, since those bits are isolated and $r\ge a+2$. Both choices obey $B_0\le L_0$ and $b\le k-2$. Thus this case contributes evenly.

The two single corrections cancel. This completes the proof draft.

The [audit](audit_shallow.py) tests the identities and the correction count independently at finite sizes. The global descent is inherited from the earlier draft. [Lean](ShallowTrace.lean) verifies the elimination from the three identities in §2, including split residue algebras. [Further Lean checks](mask-lean.md) verify the deduction in §3 from the binary probes. The rational identities and final trace correction remain outside these checks. The [two sign tests](two-masks.md) now remove the real-root restriction in the odd-class-number application. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
