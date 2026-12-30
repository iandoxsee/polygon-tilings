# Transferring an obstruction from an arbitrary earlier index

**Proof draft.** Fix coprime nonzero integers $P,Q$ with nontorsion ratio of the roots $\alpha,\beta$ of $X^2-PX+Q$. Use $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. A witness at $n$ is a first prime divisor of $U_n$ outside $\Delta=P^2-4Q$ occurring to odd order.

Take **any** $H>2$, a prime $q\ge5$ larger than all primes of $H$, and $b\ge1$. Write $C_m=\Phi_m(\alpha,\beta)$ for the homogeneous cyclotomic factor. Assume $q\nmid C_H$. This excludes only finitely many $q$ for fixed coefficients and $H$.

An odd prime $\ell\mid C_H$ can certify a witness at $Hq^b$ even though $\ell$ itself is old. The idea is to reduce the new factor modulo the old one. At a common zero the usual cyclotomic quotient becomes $0/0$. Its derivative gives an explicit unit multiplied by $q$. With **several** old primes, one computes a short list of vectors that $q$ must match for even one exponent to fail.

The test works for either sign of $\Delta$ and every coefficient parity. No angle enters. It gives sufficient conditions and does not settle [Granville's question, §7](https://arxiv.org/abs/1212.6306). We do not assert priority for the cyclotomic identities or applications.

## A first version without any polynomials to compute

If $q\equiv\epsilon\bmod H$, $\epsilon=\pm1$, then a witness exists for **every** $b\ge1$ whenever $\epsilon q$ is a nonsquare modulo one odd prime of $C_H$. In fact there is the integer congruence
$$
 C_{Hq^b}\equiv \epsilon q\,Q^{\varphi(Hq^b)/2}\pmod {|C_H|}.
$$
For other classes the multiplier replacing $\epsilon$ runs through a finite cycle. The example below uses $q\equiv 2\bmod H$.

## The general test and an example

Take the integral trace polynomials
$$
 D_j(X+X^{-1})=X^j+X^{-j},\qquad
 R_H(X+X^{-1})=X^{-\varphi(H)/2}\Phi_H(X).
$$
Use $D_0=2,D_1=x,D_{j+1}=xD_j-D_{j-1}$. Put $t=P^2/Q-2$ and $c=q\bmod H$, represented in $[1,H-1]$. Choose distinct odd primes $\ell\mid C_H$ with $\ell\nmid H$. All denominators below are invertible at these primes. For $j=0,1,\ldots$ compute modulo each $\ell$
$$
 u=D_{c^j}(t),\qquad
 B_{\ell,j}=\frac{R_H'(D_c(u))}{R_H'(u)}U_c(u,1),
$$
where $U_c(u,1)$ denotes the Lucas polynomial with coefficients $u,1$. Equivalently iterate $u\mapsto D_c(u)$ from $u=t$.

**Claim.** If there is no witness at $Hq^b$, then
$$
 \left(\frac q\ell\right)=\left(\frac{B_{\ell,b-1}}\ell\right)
 \quad\text{for each chosen }\ell .
$$
The list repeats after $d=\min\{k>0:c^k\equiv\pm1\bmod H\}$. To certify **all exponents**, check that the Legendre vector of $q$ misses all rows. There are at most $d$ rows, often fewer after duplicates are removed.

For $P=2,Q=5,H=75$,
$$
 C_{75}=144170031495601=2699\cdot2999\cdot3299\cdot5399 .
$$
At $q=677\equiv2\bmod75$ the four signs are $(+,-,+,-)$. Only four different rows occur, none a match. Hence there is a witness at **every** $75\cdot677^b$. The root discriminant is $-16$. The same method at $(P,Q,H,q)=(5,8,35,37)$ gives a second family $35\cdot37^b$ with comparable index factors, and $(6,5,25,127)$ gives a real-root example.

![The four rows for the earlier index 75 and the Legendre signs of 677.](trace-transfer.svg)

For fixed $H,P,Q,c$ and $r$ chosen primes, if the table contains $s$ distinct rows, the test certifies all exponents for a proportion $1-s/2^r$ of the primes $q\equiv c\bmod H$. Indeed CRT gives equally many reduced classes modulo $H\prod\ell$ for each vector, and the prime number theorem in progressions gives the relative density. This counts certificates, not actual failures. The pointwise test does not need any distribution theorem.

## Why failure forces a positive square

For $n=Hq^b$, $4\mid\varphi(n)$, $\Phi_n(\pm1)=1$, and $C_n$ is odd. For the last assertion, if $Q$ is odd the reduced ratio at two has order 1 or 3, whereas the odd part of $n$ contains $q\ge5$. If $2\mid Q$ one root is zero and the other is a unit.

By cyclotomic reduction any odd prime $l\mid C_n$ avoids $Q$ and the reduced ratio has order $n/l^{v_l(n)}$. This exceeds two and divides $l-1$ or $l+1$ by Frobenius. Thus $l\mid n$ is possible only at $q$, where order $H$ would imply $q\mid C_H$. Every other prime is a first divisor outside $\Delta$ with unchanged valuation in $U_n$ by cyclotomic factorization. Therefore failure implies $C_n=\pm z^2$.

Real roots give positive $C_n$ by pairing inverse roots of unity. For nonreal roots with $P$ odd, $-\Delta$ is positive and $3\bmod4$, so has an odd prime $l\equiv3\bmod4$. At this prime $C_n\equiv(P/2)^{\varphi(n)}$ is a nonzero square by coincident roots. This excludes a negative square. For $P$ even, $t\equiv-2\bmod4$ and $R_n(-2)=1$, since $4\mid\varphi(n)$. Hence $C_n=Q^{\varphi(n)/2}R_n(t)\equiv1\bmod4$. This proves positivity in every case.

## An integral identity before taking any characters

Work in $A=\mathbb Z[x]/(R_H(x))$. For $a>0$ coprime to $H$ put
$$
 F_a(x)=R_H(D_a(x))/R_H(x).
$$
This is an integer polynomial because $D_a$ permutes the distinct primitive traces, and $R_H$ is monic. At a primitive trace $w=\zeta+\zeta^{-1}$, differentiation yields
$$
 F_a(w)=a\frac{R_H'(D_a(w))}{R_H'(w)}U_a(w,1),
 \qquad U_a(w,1)=\frac{\zeta^a-\zeta^{-a}}{\zeta-\zeta^{-1}}.
$$
Here $D'_a=aU_a(x,1)$ by differentiation in $X$. After division by $a$ the expression depends only on $a\bmod H$. Importantly, it is integral **as a class in $A$**. Choose integers $r,s$ with $ra+s(a+H)=1$. Then $T_a=rF_a+sF_{a+H}$ in $A$ has exactly these divided values at every primitive trace. Hence $F_a=aT_a$ in $A$, by monic division and the distinct roots. This justifies reduction even at primes dividing the conductor, where reducing the derivative quotient directly could fail.

The chain rule, or multiplication of the two ratios, gives
$$
 T_{ab}(x)=T_a(x)T_b(D_a(x))\text{ in }A,\qquad T_1=1,\quad T_{-1}=-1 .
$$
The indices on $T$ are residue classes modulo $H$. Taking an inverse class shows $T_a$ is a unit.

Since $q\nmid H$, the identity for $\Phi_{Hq^b}$ gives
$$
 R_{Hq^b}(x)=F_q(D_{q^{b-1}}(x)).
$$
Now $R_H(t)=C_H/Q^{\varphi(H)/2}$ and $\gcd(Q,C_H)=1$. In the ring modulo $|C_H|$ the class $x=t$ is therefore a valid specialization of $A$. We obtain
$$
 C_{Hq^b}\equiv Q^{\varphi(Hq^b)/2}\ q\ T_c(D_{c^{b-1}}(t))\pmod{|C_H|}.
$$
The prime-to-$H$ restriction on the chosen $\ell$ ensures separability of the primitive roots and their inverse pairs, so the derivative formula computes the unit there. As the power of $Q$ is a square, taking quadratic characters proves the claim.

## A dyadic consequence for odd coefficients

Here is a separate test which can also handle some returning primes. Let $P,Q$ be odd and $H=3$ or $6$. Put $C=Q\bmod8$ at $3$ and $C=4-Q\bmod8$ at $6$. The following table gives $C_{Hq^b}\bmod8$ for **every** $b\ge1$.

| $C$ and $q\bmod24$ | 1 | 5 | 7 | 11 | 13 | 17 | 19 | 23 |
|---|---|---|---|---|---|---|---|---|
| 1 | 1 | 3 | 7 | 5 | 5 | 7 | 3 | 1 |
| 3 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| 5 | 1 | 7 | 3 | 5 | 5 | 3 | 7 | 1 |
| 7 | 1 | 5 | 5 | 1 | 1 | 5 | 5 | 1 |

A failure requires entry $1$ or, only if $q\mid C_H$, the residue $\epsilon q$, where $\epsilon=\pm1$ equals $q\bmod3$. Indeed the order argument allows only a signed square or a signed $q$ times a square. The sign of a square was handled above. For the other possibility $C_{Hq^b}\equiv1\bmod3$ fixes the sign. To see this, if $3\mid Q$ use the nonvanishing root. Otherwise the reduced ratio has order dividing four, and raising it to $q^{b-1}$ keeps this property. Its trace $u$ is $0,2$ or $-2$ modulo three. For $u=0$ both linear polynomials $R_3(x)=x+1,R_6(x)=x-1$ are units and $D_q(u)=u$, giving quotient one. For $u=\pm2$, evaluate $R_{Hq}(\pm2)=1$ as above.

In particular **if $C=5$ or $7$ and $q\equiv5,7,17,19\bmod24$, there is a witness for every exponent, including when $q\mid C_H$**. For $C=1$ or $5$ the extra columns $11,13$ are certified whenever $q\nmid C_H$.

For the table, sample the roots to the power $q^{b-1}$. Their sum is odd by reduction modulo two since $3\nmid q^{b-1}$, and their product is $Q\bmod8$. Hence the sampled trace is $Q-2\bmod8$. At $H=6$ negate that trace, using oddness of $D_q$. In both cases the required residue is
$$
 L_q(x)=\frac{D_q(x)+1}{x+1},\qquad x=C-2,
$$
evaluated as a polynomial, with the square power of $Q$ equal to one modulo eight. To avoid division by two define $L_j(x)=(D_j(x)-D_j(-1))/(x+1)$ for all $j$. Starting at $0,1$, iterate
$$
 L_{j+1}=x L_j-L_{j-1}+D_j(-1),\qquad D_j(-1)=\begin{cases}2&3\mid j,\\-1&3\nmid j.\end{cases}
$$
For each of the four rows the pair at $24,25$ returns to $0,1\bmod8$, proving periodicity by recurrence.

[Reproduce the finite checks](audit_trace_transfer.py) with Python 3 and SymPy. These include the period and table, the three examples, and 420 integral polynomial comparisons. No end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the proof draft and checks.
