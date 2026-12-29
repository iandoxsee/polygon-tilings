# Removing a returning prime with divisors of its neighbors

**Proposed theorem for review.** Let $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$ for coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$. A witness is a prime outside the discriminant that divides $U_n$ to odd order and divides no earlier positive-index term.

Write $N=h q^e$ where $q$ is its largest prime, $q\nmid h$, $e\ge2$, every prime of $h$ occurs at least twice and $h$ has an odd prime factor. Suppose $q\equiv1\bmod h$, precisely a situation in which $q$ can return from an earlier term. The test below gives a witness at $N$ and also at $2N$ when $N$ is odd. There is no bound on $h$, $q$ or the exponents. In particular, **for every such $h$ the test succeeds on an infinite arithmetic progression of possible prime values of $q$**, meaning every prime in the progression works.

**Idea.** The [four-slope argument](crossings.md) gives a contradiction provided a few units have square values at the returning prime. We may replace each multiplier by another in the same residue class up to sign. The useful replacements are divisors of $q-1$ or $q+1$. The [earlier-term residue argument](two-routes.md#1-which-primes-can-return) then forces the square values we need. Different multipliers can use different neighbors of $q$.

![Eight required residue classes modulo 49 can all be represented by divisors of 217170](joint.svg)

## 1. The divisor test

Let $A$ be the product of the distinct odd primes dividing $h$ and put $B=h/A$. For each modulus $m$ used below put
$$
 \mathcal R_m(q)=\{\pm d\bmod m:\ d>0\text{ odd},\ (d,A)=1,\ d\mid q-1\text{ or }d\mid q+1\}.
$$
A fraction in $T$ denotes an inverse modulo $A$. Take
$$
 T=\begin{cases}
 \{\pm1,\pm1/2\} & N\text{ odd},\\
 \{\pm1/2,\pm1/4\} & N\text{ even}.
 \end{cases}
$$

**Criterion.** Require the following memberships.

* For each $t\in T$, require $1+Bt\in\mathcal R_h(q)$. For odd $N$ also require $2+2Bt\in\mathcal R_h(q)$.
* Require $1,2$ and every $t,2t$ for $t\in T$ to belong to $\mathcal R_A(q)$.
* For even $N$ require $1+2A\in\mathcal R_{4A}(q)$.

The first row is independent of the representatives of $t$ because $BA=h$. These tests concern at most eight classes at the top, even when $h$ contains many primes. The stronger condition that $\mathcal R_h(q)$ contain every unit class suffices, since $A\mid h$ and $4A\mid h$ when $N$ is even. Each required class is a unit, as $A\mid B$ and $4\mid B$ when $N$ is even.

To obtain an explicit infinite family, take $q$ prime and congruent to 1 modulo the least common multiple of $8$, $2h$ and all odd $d<h$ coprime to $h$. Every unit class modulo $h$ then has an odd representative up to sign among these $d$. For odd $h$ one of $x,h-x$ is odd, and for even $h$ every unit is odd. Dirichlet's theorem supplies infinitely many such primes. It suffices instead to choose one positive odd representative up to sign for each required class in its own modulus and include just these representatives along with $8,2h$ in the least common multiple.

## 2. Proof

Fix $n=N$ or, for odd $N$, $n=2N$. Suppose a witness is absent. The [four-slope draft](crossings.md#1-the-two-sign-equations-we-need) rules out zero contribution at $q$, so assume the returning prime contributes odd valuation. Write $D=n/\operatorname{rad}(n)$, $H=n/q^e$ and $b=\operatorname{rad}(H)$. By [the residue lemma](two-routes.md#1-which-primes-can-return), $(-1)^{(q-1)/2}q\equiv1\bmod h$. As $q\equiv1\bmod h$ and $h>2$, $-1$ is a square modulo $q$. So is $Q$ by the same lemma. For every divisor representative $d$ used in §1 we have
$$
 2d\mid q-1\quad\text{or}\quad 2d\mid q+1,\qquad b\nmid2d.
$$
The first assertion uses oddness of $d$ and the second uses $A>1$ and $(A,d)=1$. Thus **every prime factor of $U_{2Dd}$ is a square modulo $q$**, again by the residue lemma.

Let $\alpha,\beta$ be the characteristic roots, $\gamma=\alpha/\beta$, $V_j=\alpha^j+\beta^j$. At the returning prime the reduction $z$ of $\zeta_N$ is $\gamma$ or $\gamma^{-1}$ for $n=N$, and $-\gamma$ or $-\gamma^{-1}$ for $n=2N$. This follows from the norm element in [the comparison](comparison.md#1-isolate-first-appearances). It has order $h$. Inversion does not change $E_r(x)=x^{(1-r)/2}(1-x^r)/(1-x)$, so take $z=\gamma$ or $-\gamma$ respectively.

Use $s=Aq$ and take a level $m=N,s$, or also $4s$ for even $N$. Put $u=N/m$. The order $c$ of $z^u$ is respectively $h,A,4A$, since $u$ is respectively $1,B q^{e-1},(B/4)q^{e-1}$. If an odd multiplier $r$ represents a class in $\mathcal R_c(q)$, choose $d$ as above with $r\equiv\pm d\bmod c$. Then $E_r(z^u)=\pm E_d(z^u)$. Indeed negating the exponent changes the sign, and two odd exponents congruent modulo the order have equal geometric numerators and prefactors differing by a square root of one.

If $z^u=\gamma^u$, then
$$
 E_d(z^u)=\frac{U_{ud}}{U_u Q^{u(d-1)/2}}.
$$
Here $u\mid2D$, so $U_u,U_{ud}$ divide $U_{2Dd}$. If $z^u=-\gamma^u$, then
$$
 E_d(z^u)=(-1)^{(d-1)/2}\frac{V_{ud}}{V_u Q^{u(d-1)/2}}.
$$
This case occurs only for $n=2N$ with $N$ odd, where $u\mid D$. Now $V_u$ and $V_{ud}$ divide $U_{2Dd}$ by $U_{2j}=U_j V_j$. Both identities follow by substituting the roots. The nonzero integer terms in either ratio are squares at $q$ since their prime factors are residues and $-1$ is a square. Thus **the local bit vanishes** at every indicated test.

For clarity, these are all the multipliers used in [the four-slope contradiction](crossings.md#3-count-crossings-keeping-the-unfinished-block). Use positive even lifts $t$ of the specified fractions modulo $s$, which reduce to the same fractions modulo $A$.

* At $N$, $r=1+tN/s$ reduces to $1+tB\bmod h$ since $q\equiv1\bmod h$. At odd $N$ the extra test $2r+N$ reduces to $2+2tB$.
* At $s$, the base floors use $t+s$ and, for odd $N$, $2t+s$. The parity checks for odd $N$ use $2s-1$ and $s+2$.
* At $4s$ the parity checks for even $N$ use $8s-1$ and $2s+1$, reducing to $-1$ and $2A+1\bmod4A$.

All these classes are covered. The base-floor comparison in that argument only needs independence across the displayed slopes. The remainder of the odd or even crossing contradiction now applies unchanged. This proves the criterion.

## 3. A returning prime above 100,000

Take $h=49$ and $q=217169$. Then $q-1=2^4\cdot7^2\cdot277$ and $q+1=2\cdot3^2\cdot5\cdot19\cdot127$. Here $A=B=7$. The following choices verify the top row. Classes are shown up to sign.

| Class modulo 49 | 5 | 6 | 8 | 9 | 12 | 16 | 20 | 22 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Odd divisor of $q+1$ | 5 | 1905 | 57 | 9 | 2413 | 1143 | 127 | 855 |

Modulo 7 the odd divisors $1,5,3$ represent $1,2,3$ up to sign. Thus the conclusion holds at $49q^e$ and $98q^e$ for every $e\ge2$, uniformly in the coefficients. There really can be an earlier occurrence here. For $P=1,Q=300146$ the first zero of $U_j\bmod q$ at a positive index is at 49, as one can check by iterating the recurrence.

An even example is $h=100$, $q=129401$. The required classes modulo 100 up to sign are $19,21,39,41$, represented by $819,21,39,1659$ dividing $q+1=2\cdot3^2\cdot7\cdot13\cdot79$. Modulo 5 use $1,3$, and modulo 20 use $9\equiv-11$. This covers $100q^e$ for all $e\ge2$.

[The audit](audit_joint.py) generates the actual multipliers at exponents 2, 3 and 4, verifies the divisor representatives and checks the first occurrence by direct recurrence in both examples. [Output](audit_joint.txt). With Python 3.10+ and SymPy, run

~~~sh
python3 -B audit_joint.py | diff - audit_joint.txt
~~~

**Limits.** This gives sufficient conditions. It does not cover every $q\equiv1\bmod h$. When $q\equiv-1\bmod h$ a putative failure makes $-1$ a nonsquare, and discarding signs in §2 would be invalid. The argument depends on the earlier drafts and awaits review. No end-to-end Lean verification or claim of priority is intended. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments and examples.
