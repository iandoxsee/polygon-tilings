# Squarefree indices and the discriminant

**Elementary proof draft.** Let $P,Q$ be coprime nonzero integers, $Q\equiv2\bmod4$, $\Delta=P^2-4Q<0$. Write $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime outside $\Delta$ dividing $U_n$ to odd order and dividing no earlier positive-index term.

Take **any squarefree** $n$ with at least two odd prime factors. Write
$$
 n=Hq,\qquad H=2^b h,\qquad q\text{ the largest prime of } n,\quad b\in\{0,1\}.
$$
Thus $h>1$ is odd. The following conditions are necessary if there is **no witness**.

1. The first appearance of $q$ is at $H$. With $\epsilon=(-1)^{(q-1)/2}$, the discriminant satisfies $(\Delta/q)=-\epsilon$, and $H\mid q+\epsilon$. In particular $q>h$.
2. If $q\equiv3\bmod4$, then $q\equiv3\bmod8$ and **every prime factor of $(q-1)/(2h)$ is $1\bmod4$**. In particular $h\equiv1\bmod4$.
3. If $q\equiv1\bmod4$, then for every odd $r\mid(q+1)/H$,
$$
 \operatorname{sgn}(U_{rH}/U_H)=(-1)^{(r-1)/2}.
$$
There is also an interval restriction in §4.

In particular all indices outside the specified returning-prime cases have witnesses. There is no bound on the number or size of the prime factors. The argument leaves some returning-prime cases open.

**Idea.** At a squarefree index, the homogeneous cyclotomic factor is $3\bmod4$. If it were a square up to sign, that sign would be negative. But the two roots coincide modulo any prime dividing the discriminant. At such a prime the cyclotomic factor is a nonzero square. The negative discriminant supplies a prime $3\bmod4$, giving a contradiction. When an old prime contributes, the same discrepancy determines its splitting behavior.

![For P equal to 1 and Q equal to 2 the cyclotomic factor at 35 is 19951. Neither choice of sign gives a square.](sqfree.svg)

The [two-prime argument](transport.md) uses only §§1–2 below. It treats all $n=pq$ and $2pq$ for distinct odd primes with $pq>15$, including the returning-prime case.

## 1. The cyclotomic factor

Let $\alpha,\beta$ be the roots of $X^2-PX+Q$, let $\gamma=\alpha/\beta$, and write $V_i=\alpha^i+\beta^i$. Then $U_i=(\alpha^i-\beta^i)/(\alpha-\beta)$. The ratio is nontorsion since otherwise $P^2/Q=2+\gamma+\gamma^{-1}$ would be an integer, impossible by coprimality and even $Q$. In particular $U_i,V_i$ are nonzero for $i>0$.

Let $\Phi_m$ be the usual cyclotomic polynomial, and put $A_m=\beta^{\varphi(m)}\Phi_m(\gamma)$ for $m>1$. These are rational integers by symmetry and integrality, and $U_n=\prod_{m\mid n,\ m>1}A_m$. If a prime $l$ divides $A_n$, then $l\nmid Q$ by the recurrence modulo $l$. In a residue field at $l$ the ratio has order $n$ for $l\nmid n$ and $n/l$ for $l\mid n$. Indeed in the second case $\Phi_n(X)\equiv\Phi_{n/l}(X)^{l-1}\bmod l$ by the cyclotomic quotient formula, and $n$ is squarefree. The order in either case exceeds two. Hence $l\nmid\Delta$, and the order divides $l-1$ or $l+1$ by Frobenius. Also $l$ is odd since $2\mid Q$.

For $l\nmid n$ this proves primitivity and the valuation in $U_n$ equals the valuation in $A_n$. For $l\mid n$ the only option is $q$, since for a smaller odd prime neither neighbor is divisible by $q$. Thus without a witness
$$
 A_n=\pm z^2\quad\text{or}\quad A_n=\pm qz^2
$$
for a nonzero integer $z$. In the latter case $q$ first appears at $H$.

## 2. The sign and the discriminant

Put $t=Q/2$, an odd positive integer. We claim
$$
 A_n\equiv 1-2t+4b\pmod8. \tag{1}
$$
Modulo two the root polynomial has two simple roots. Lift each successively to moduli four and eight by choosing the unique lift at each step, and label the odd root $\alpha$. Then $\beta/\alpha=Q/\alpha^2\equiv2t\bmod8$ and $\alpha^{\varphi(n)}\equiv1\bmod8$. The Möbius product $\Phi_n(X)=\prod_{d\mid n}(1-X^d)^{\mu(n/d)}$ has linear coefficient $-\mu(n)$ and quadratic coefficient congruent modulo two to $[\mu(n)=-1]+b$. Substituting $2t$ gives (1) for both values of $\mu(n)$ since $4t+4\equiv0\bmod8$. In particular $A_n\equiv3\bmod4$.

At any odd prime $l\mid Q\Delta$ the integer $A_n$ is a nonzero square modulo $l$. At $l\mid Q$ it reduces to $P^{\varphi(n)}$. At $l\mid\Delta$ it reduces to $(P/2)^{\varphi(n)}$ because $\Phi_n(1)=1$ at an index with two distinct prime divisors. The positive integer $-\Delta=4Q-P^2$ is $3\bmod4$, so it has a prime divisor $3\bmod4$. This rules out $A_n=-z^2$, and (1) already rules out $+z^2$.

Write $q^*=\epsilon q$. We are left with
$$
 A_n=-q^*z^2,\qquad q^*\equiv-1+2t-4b\pmod8. \tag{2}
$$
Let $\chi_4(X)=(-1)^{(X-1)/2}$ for each odd integer $X$, including negative ones. At **any** odd prime $l$ where $A_n$ is a nonzero square, quadratic reciprocity gives
$$
 (l/q)=(q^*/l)=\chi_4(l). \tag{3}
$$
Multiplying over $-\Delta$ gives $(-\Delta/q)=-1$, so $(\Delta/q)=-\epsilon$. Thus $H\mid q+\epsilon$ by the order argument. Since $h$ is odd, $h\le(q+1)/2<q$. We will also use $(Q/q)=(-1)^b$, which follows from (3) at the factors of $t$ and $(2/q)=(-1)^b\chi_4(t)$ by (2).

## 3. Testing more integers

Every odd prime $l\mid H$ already satisfies (3), because $q^*\equiv-1\bmod H$. Suppose $l$ is odd, $l\nmid qHQ\Delta$, and the reduced ratio $x=\gamma$ has order dividing $q-1$ or $q+1$, different from $H$. Then $\Phi_H(x)\ne0$, and
$$
 A_n=\beta^{(q-1)\varphi(H)}\frac{\Phi_H(x^q)}{\Phi_H(x)}
     =Q^{\varphi(n)/2}
$$
in the residue field. Indeed the quotient is one for $x^{q-1}=1$ and $x^{-\varphi(H)}$ for $x^{q+1}=1$ by reciprocity of the polynomial. In each case use $x^{(q\mp1)\varphi(H)/2}=1$, respectively. Since $4\mid\varphi(n)$ the value is a nonzero square. Thus (3) holds again.

For any odd integer $X$ prime to $q$ whose prime factors obey (3), multiplicativity gives
$$
 (X/q)=
 \begin{cases}
 \chi_4(X),&\epsilon=-1,\\
 \operatorname{sgn}(X)\chi_4(X),&\epsilon=1.
 \end{cases} \tag{4}
$$
The distinction comes from the factor $-1$ in a negative integer.

**Multiples of the first index.** Take any odd $r\mid(q+\epsilon)/H$. Put
$$
 X=U_{rH}/U_H=\sum_{i=0}^{r-1}(\alpha^H)^i(\beta^H)^{r-1-i}.
$$
This is an integer congruent to $1\bmod4$. Indeed modulo four the even root to power $H\ge3$ vanishes and the odd root has even exponent $H(r-1)$. At $q$, the two $H$th powers coincide in the prime field by Frobenius, so $X\equiv r(\alpha^H)^{r-1}\not\equiv0\bmod q$.

Every odd prime $l\mid X$ satisfies (3). The only case left by the preceding tests is when the reduced ratio has order $H$. But then the geometric sum forces $l\mid r$, and $q^*\equiv-1\bmod r$ gives (3) directly. Consequently
$$
 (X/q)=(r/q)=\chi_4(r).
$$
For $\epsilon=1$ this proves the claimed sign condition. For $\epsilon=-1$ every such $r$ must be $1\bmod4$. Taking each odd prime divisor separately proves the assertion about odd prime factors of $(q-1)/(2h)$.

## 4. Two adjacent exponents

Put $k=(q+\epsilon)/2$ odd and $j=k-\epsilon$ even. Here $k\ge3$ and $j\ge2$. We may replace $P$ by $|P|$ since this only changes signs of recurrence terms. Define $W=V_k$ for $b=0$ and $W=U_k$ for $b=1$.

The four odd integers $P,U_j,V_j,W$ satisfy (4). For $P$ the reduced ratio at an odd prime divisor has order two. For $U_j,V_j$ it has order dividing $2j=q-\epsilon$, not $H$, since $h>1$ divides $q+\epsilon$. For $W$ the order divides $2k=q+\epsilon$ and cannot be $H$. Indeed a ratio of order $H$ has $k$th power $+1$ when $b=0$ and $-1$ when $b=1$, opposite to the value required for $W$ to vanish. These arguments exclude $q$ itself from all four integers, and primes dividing $Q\Delta$ were already handled.

At $q$ we have $\alpha^k=(-1)^b\beta^k$. Substitution in the two root formulas gives
$$
 \frac{V_j}{U_j}=
 \begin{cases}-\epsilon P,&b=0,\\-\epsilon\Delta/P,&b=1,\end{cases}
 \qquad
 \frac W{U_j}=
 \begin{cases}
 2,&\epsilon=-1,\ b=0,\\
 2/P,&\epsilon=-1,\ b=1,\\
 -2Q,&\epsilon=1,\ b=0,\\
 2Q/P,&\epsilon=1,\ b=1.
 \end{cases}
$$
Modulo four, $U_j\equiv P$, $V_j\equiv1$, and $W\equiv-P$ or $-1$ according as $b=0$ or $1$. For example, modulo four the odd root is $P-2\equiv-P$ and the even one is $2$, and their difference is $P$.

If $\epsilon=-1$, compare the character of $W/U_j$ with (4). In both cases $(2/q)=-1$. Hence $q\equiv3\bmod8$, and $(q-1)/(2h)$ is odd. Its factors are all $1\bmod4$ by §3, so $h\equiv1\bmod4$.

If $\epsilon=1$, using $(\Delta/q)=-1$ and $(Q/q)=(-1)^b$ gives
$$
 \operatorname{sgn}(U_jV_j)=(-1)^b,\qquad
 \operatorname{sgn}(WU_j)=(-1)^{b+1}(2/q).
$$
Let $\theta=\arccos(|P|/(2\sqrt Q))\in(0,\pi/2)$ and let $\xi=\theta$ if $b=0$, $\xi=\pi/2-\theta$ if $b=1$. Write $x=j\xi\bmod\pi$ in $[0,\pi)$. By the signs of $\sin(j\theta)$ and $\cos(j\theta)$, the first equality gives $0<x<\pi/2$. Since $k=j+1$, the second gives
$$
 x+\xi>\pi/2\quad(q\equiv1\bmod8),\qquad
 x+\xi<\pi/2\quad(q\equiv5\bmod8).
$$
Indeed for odd $n$ the sign of $WU_j$ is that of $\cos(x+\xi)$, and for even $n$ reflection through $\pi/2$ reverses that sign. Equality is impossible by nontorsion.

## 5. Counting the remaining squarefree indices

Among squarefree $n\le X$ with at least two odd prime factors, at most $O(X/\log X)$ can fail **for any choice of coefficients in this family**, with an absolute implied constant. For one fixed pair $P,Q$ the bound improves to $O_{P,Q}(X^{2/3}/\log X)$.

Indeed $H\mid q\pm1$ and $Hq\le X$ imply $H\le\sqrt X+1$. For $H\le X^{5/12}$ use the Brun–Titchmarsh inequality in the two classes $\pm1\bmod H$ up to $X/H$. This gives $O(X/(H\varphi(H)\log X))$ choices. For larger $H$ the trivial count $O(X/H^2+1)$ sums to $O(X^{7/12})$. The first estimate sums to $O(X/\log X)$ since $\sum_{H>Y}1/(H\varphi(H))\ll1/Y$ for $Y\ge1$. For this tail bound use $H/\varphi(H)=\sum_{d\mid H}\mu^2(d)/\varphi(d)$, giving bounded mean by convergence of $\sum_d\mu^2(d)/(d\varphi(d))$ via its Euler product, then sum over dyadic intervals.

For fixed coefficients and $H\le X^{1/3}$, instead count primes $q\mid U_H$ with $q\ge H-1$. Since $0<|U_H|\le C_{P,Q}^H$ for some fixed $C_{P,Q}>1$, there are $O_{P,Q}(H/\log H)$ choices. Summing to $X^{1/3}$ and using the tail bound above that cutoff gives the stated estimate.

These bounds concern mixed squarefree indices. The prime and twice-prime cases, if included, require a separate argument for the fixed-coefficient bound.

## 6. Formal check and scope

Put $D=-\Delta>0$. By the computation in §2, $A_n$ is a nonzero square at every prime divisor of $D$, so its Jacobi symbol modulo $D$ is one. [Lean](Squarefree.lean) checks that if $A\equiv D\equiv3\bmod4$, $(A/D)=1$ and $A=\pm d z^2$, then $(D/d)=-1$. In particular $d=1$ is impossible, and $d=q$ gives the discriminant constraint of §2. [Axioms](squarefree-lean.txt). This formalizes the obstruction after the cyclotomic and residue inputs, which remain on paper.

~~~sh
cd ../../lean
lake env lean ../lucas-frontier/sieve/Squarefree.lean | diff - ../lucas-frontier/sieve/squarefree-lean.txt
~~~

The counting argument uses the classical Brun–Titchmarsh bound $\pi(x;m,a)\le2x/(\varphi(m)\log(x/m))$ for $x>m$ and $(a,m)=1$, in the form of H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), 119–134. This draft concerns [Granville, §7](https://arxiv.org/abs/1212.6306). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, implementation and writing. Independent review is pending.
