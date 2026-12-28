# Real Lucas sequences with $Q$ four times an odd square

**Working proof for independent review.** Ian Doxsee used Astra 6.3 extensively in this project. ChatGPT and Codex assisted with the mathematics, verification and exposition. No claim of priority is made.

Take $s\equiv 2\pmod4$, $s>0$, $P$ odd with $(P,s)=1$ and $|P|>2s$. Put $Q=s^2$ and
$$
 U_0=0,\quad U_1=1,\quad U_{j+2}=P U_{j+1}-Q U_j.
$$
**Claim.** For every $n\ge 5$, some prime outside $P^2-4Q$ first occurs at $n$ with odd exponent. This is sharp. At $P=19$, $s=6$ the fourth term is $19\cdot 17^2$ and $19$ divides the second term.

The family includes pairs beyond doubling an integer Lucas sequence. At $P=7$, $Q=4$ neither $7+4$ nor $7-4$ is a square. The idea is to take a square root of the ratio of the two characteristic roots and work at twice the desired index.

## The doubled conductor

Take $P>0$ since negating it changes only signs. Let $\alpha,\beta$ be the roots with $\alpha >\beta >0$. Then $z=\alpha /s$ satisfies $z+z^{-1}=P/s$ and $\alpha /\beta =z^2$. For $m>2$ put $\zeta_m=\exp(2\pi  i/m)$, $\xi_m=\zeta_m+\zeta_m^{-1}$, $K_m=\mathbb Q(\xi_m)$ and
$$
 D_m=N_{K_m/\mathbb Q}(P-s\xi_m)=\beta^{\varphi (m)/2} \Phi_m(z).
$$
Here $\Phi_m$ is the ordinary cyclotomic polynomial. The equality follows by pairing inverse roots, using $s/z=\beta$. These norms are positive odd integers coprime to $s$. With $M=2n$, the homogeneous factor $A_n=\beta^{\varphi (n)}\Phi_n(\alpha /\beta)$ equals $D_M$ if $n$ is even, and $D_M D_n$ if $n$ is odd, by factoring $\Phi_n(Z^2)$.

Set $D=D_M$, $\xi =\xi_M$, $K=K_M$, $B=P-s\xi$, $\zeta =\zeta_M$. For a prime $l\mid D$, reduce at a prime above $l$ dividing $B$ and extend to a field containing $\zeta$ and $z$. The reduction of $\zeta$ has order $M/l^{v_l(M)}$ by reducing $\Phi_M$. Both possible reductions of $z$ lie in $\{\zeta,\zeta^{-1}\}$ since they solve $Z^2-(P/s)Z+1=0$.

If $l\nmid M$, the order of $\alpha /\beta$ is $n$. Hence $l$ avoids the discriminant and first occurs at $n$. Its valuation in $U_n$ equals its valuation in $D$, since $U_n=\prod_{d\mid n,d>1}A_d$ and in the odd case $l$ cannot divide $D_n$ as well. Indeed order $n$ and order $2n$ for the reductions of $z$ would be incompatible, even at different primes above $l$, since the two roots are inverse in the algebraic closure of the same finite field.

If $l\mid M$ then $l$ is odd and $e=M/l^{v_l(M)}$ divides $l-1$ or $l+1$ by Frobenius on the two roots. No odd prime larger than $l$ can divide $e$. Thus failure forces either $D$ square or $D=q y^2$ with $q$ the largest odd prime dividing $M$, $M=q^a e$ and $e\mid q\pm 1$. Here $e$ is even.

## Comparing with the base-two repunit

For positive odd $k$ coprime to $M$ let
$$
 E_k=\zeta^{(1-k)/2}(1-\zeta^k)/(1-\zeta).
$$
This is a real cyclotomic unit by geometric summation and inversion of $k$ modulo $M$. It is an integral polynomial in $\xi$ by collecting opposite powers. Write $J_B(E_k)$ for the Jacobi symbol modulo $D$ evaluated at $\xi =P/s$. This is well-defined since $s$ is invertible modulo $D$ and the minimal polynomial of $\xi$ at $P/s$ equals $D/s^{\varphi (M)/2}$.

Put $B_0=5-2\xi$, of norm $D_0=\Phi_M(2)$ by the same inverse pairing. Choose $\delta =\pm 1$ with $P\equiv \delta \pmod4$. Then $B\equiv \delta B_0\pmod4$, and
$$
 J_B(E_k)=J_{B_0}(E_k)\cdot(N_{K/\mathbb Q}E_k)^{(1-\delta)/2}.                 \tag{1}
$$
To see this, apply quadratic Hilbert reciprocity to $(B/(\delta  B_0),E_k)$. The ring of integers of $K$ equals $\mathbb Z[\xi ]$, by taking conjugation invariants in $\mathbb Z[\zeta ]=\mathbb Z[\xi ]+\zeta \mathbb Z[\xi ]$. At each rational prime dividing $D$ there is only one prime ideal dividing $B$, of residue degree one, because $\xi =P/s$ in the residue field. Its valuation of $B$ is the rational valuation in $D$. The same holds for $B_0$, so the odd finite symbols multiply to the quotient of the two Jacobi symbols, even if the norms share primes. Above two the first entry is $1+4x$ for integral $x$, giving a split or unramified extension by $T^2-T-x$ in which units are norms. At infinity $B,B_0$ are totally positive, giving the indicated sign.

At $B_0$ the trace is $5/2$, so evaluating the symmetric Laurent polynomial at $\zeta =2$ gives $2^{-(k-1)/2}(2^k-1)$. For $k\equiv 1\pmod4$ the power of two is a square modulo $D_0$. Hence for $uk\equiv 1\pmod M$, $u>0$,
$$
 J_{B_0}(E_k)=\left(\frac{2^k-1}{\Phi_M(2)}\right)=(-1)^{N(M,u)},\qquad
 N(M,u)=\mu^2(M)+\#\{i:1\le i<2uR/M,\ (i,M)=1\},
$$
where $R=\operatorname{rad}(M)$. This is [Granville, equation (5), proved in §3b](https://arxiv.org/abs/1212.6306), for $b=3,c=-2$, $x_k=2^k-1$. The parity is periodic modulo $M$ since translating $u$ by $M$ adds two full periods.

## Removing the reference sign

If $M=2^b d$ with $d>1$ odd then $N_{K/\mathbb Q}E_k=1$ whenever $k\equiv 1\pmod4$. For $d=1$ impose $k\equiv 1\pmod8$ instead.

Indeed the sign of the norm is the product of the signs of $\sin(\pi kj/M)$ over units $0<j<M/2$. When $4\mid M$ and $M>4$, pair $j$ with $M/2-j$. Their product has the sign of $\sin(2\pi kj/M)$ since $k\equiv 1\pmod4$. This reduces to conductor $M/2$. At conductor 4 the sign is positive for $k\equiv 1\pmod8$. At conductor $2d$ with $d>1$ odd, put $j=d-2r$. The product is that of the signs of $\cos(\pi kr/d)$ over units $0<r<d/2$. Write $kr=hd\pm r'$ with $0<r'<d/2$. These $r'$ permute the representatives, and $h\equiv r-r'\pmod2$ since $k,d$ are odd. Therefore the product is positive.

## Parity witnesses

We require units $u,u'$ modulo $M$ with $N(M,u)$ and $N(M,u')$ of opposite parity. In the extra-prime case $D=q y^2$ require $u\equiv u'\pmod e$ as well.

* For $M$ a pure power of 2, $M\ge 16$. Choose $u=1,u'=1+M/2$. The counting bounds are $4/M$ and $2+4/M$, so only 1 is added. Both inverses are 1 modulo 8. There is no odd old prime.
* For other $M$, Granville's Proposition 4.1 supplies such a pair in the square case since $M\ge 10$. For the extra-prime case apply Proposition 5.3 with $M=q^a e$, $e\ge 2$, $e\mid q\pm 1$. When $a\ge 2$ this gives the pair directly, including $q=3,e=2$. For $a=1$ use the inclusion-exclusion step of Lemma 5.2. The interval between $2uR/M$ and $2u'R/M$ has length divisible by $2\operatorname{rad}(e)$, so counting just the integers coprime to $e$ gives even parity. Deleting multiples of $q$ leaves the parity of the count on the interval with endpoints divided by $q$, exactly the difference in Proposition 5.3 at $e$.
* If $4\nmid M$ choose the inverse lifts $k,k'$ to be 1 modulo four, possible since the inverses are odd. Suppose now that $4\mid M$. In the extra-prime case $4\mid e$, so $u,u'$ already agree modulo four. If both are 3 modulo four, negate both modulo $M$. This preserves their parity difference. Indeed, reflecting the count by $i\mapsto 2R-i$ changes its parity by a constant for every unit $u$. The full count in $(0,2R)$ is even, and the endpoint $2uR/M$ is a unit integer for all units $u$ exactly when $M/R=2$, otherwise never integral. In the square case we can negate independently unless $M/R=2$.
* In that last square case $M=4d$ with $d>1$ odd squarefree. Take $u\equiv 1\pmod4$, $u\equiv -2\pmod d$, $u'=u+4$. Both are units. The interval $[u,u+4)$ contains exactly one unit, $u$ itself.

Thus positive inverses $k,k'$ meet the restrictions on the reference sign. In the extra-prime case they can additionally be chosen congruent modulo $2e$. When $4\nmid M$ this follows from their congruence modulo $e$ and 1 modulo four. When $4\mid M$ adjust one by $M$ if necessary, since $M/e$ is odd.

## Conclusion

By (1) and Granville's sign formula these two units have opposite Jacobi symbols at $B$. A square denominator would give two positive signs. For $D=q y^2$ only the residue at $q$ matters. There $\zeta$ has order $e\ge 2$, so the expression for $E_k$ depends only on $k$ modulo $2e$. The two residues are equal, again impossible.

This argument imposes no restriction on the prime factorization of $n$. It leaves nonsquares and squares of multiples of four outside the present argument for $4\mid Q$. It is a written proof, without a Lean verification.
