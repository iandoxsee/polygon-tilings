# A deterministic moving test for prime powers at nonreal roots

[Optimal binary rows](reachable.md) · [Order reduction](local-words.md) · [Finite checks](check_reachable_jacobi.py)

**Paper argument for review.** Take coprime integers $P,Q$ with $P$ odd, $Q\equiv2,3\bmod4$, $R=Q-P^2>0$, $3\nmid R$. These parameters are eligible since $0<P^2/Q<1$ cannot be a rational algebraic integer. Write $\Delta=P^2-4Q$.

For $n=p^e>30$, $e\equiv2\bmod3$, $p\ge5$ prime, $p\nmid\Delta$, there is a witness in each of the following cases.

* $p\equiv1\bmod3$.
* Some prime $l\equiv3\bmod4$ divides $R$.
* $p\equiv-1\bmod3$ and $v_3(p+1)$ differs from the first integer $a\ge1$ at which $C_{3^{a+1}}<0$. If there is no such integer, all these primes work.

In particular **$(P,Q)=(1,50)$ has a witness at every prime power $p^e>30$ with $e\equiv2\bmod3$**, including the primes of the discriminant. This method gives individual tests, independently of any eventual prime-square or height theorems. It does not resolve the other exponents.

## 1. A moving Jacobi symbol

Write $V_j=\alpha^j+\beta^j$, $U_j=(\alpha^j-\beta^j)/(\alpha-\beta)$, and $C_m=\Phi_m(\alpha,\beta)$. For $k=3^a$, $a\ge1$, put
$$
            C=C_{3k}=V_k^2-Q^k=\Delta U_k^2+3Q^k.
$$
We claim
$$
                         C\equiv1\pmod4,\qquad
                  \left(\frac{3R}{|C|}\right)=-1.                 \tag{1}
$$
For even $Q$, $V_k$ is odd. For odd $Q$, $4\mid V_3=P(P^2-3Q)$ and $4\mid V_k$ by tripling. This gives the residue modulo four. Modulo 3, $U_k=\Delta^{(k-1)/2}$ by Frobenius, so $C\equiv\Delta\equiv-R\ne0$. Modulo $R$, $U_3=-R$ divides $U_k$, giving $C\equiv3Q^k$. Also $(C,Q)=1$, hence $(C,\Delta)=1$.

Write $R=2^b s$, $s$ odd, $b=0$ or 1. For every positive odd $d$ the signed congruence $C\equiv1\bmod4$ gives $(d/|C|)=(C/d)$ by reciprocity, including negative $C$. As $Q\equiv P^2\bmod s$ this gives
$$
 \left(\frac{3R}{|C|}\right)
   =-\left(\frac R3\right)\left(\frac3s\right)
      \left(\frac2{|C|}\right)^b
   =-(-1)^b(-1)^{(s-1)/2}\left(\frac2{|C|}\right)^b.
$$
For $b=0$, $s\equiv1\bmod4$. For $b=1$, $C\equiv-Q\bmod8$ and $2s\equiv Q-1\bmod8$, giving $(2/|C|)=-(-1)^{(s-1)/2}$. This proves (1).

## 2. Evaluating the actual two-entry vector

Write $\varepsilon=\pm1$ according as $p\equiv\pm1\bmod3$, and take $k=3^{v_3(p-\varepsilon)}$. Then
$$
             \left(\frac{C_{p^e}}{|C_{3k}|}\right)
                      =-\left(\frac{\varepsilon}{|C_{3k}|}\right). \tag{2}
$$

Indeed at each prime $l\mid C_{3k}$ the ratio $g=\alpha/\beta$ has exact order $3k$, since $l\nmid 3Q\Delta$. The element $Q$ is square modulo $l$: $P^2/Q=(g^{1/2}+g^{-1/2})^2$, with the half-power inside the odd-order group. Its trace is Frobenius invariant and nonzero. More explicitly choose $z=g^{1/2}$ in this group, $B=\alpha/z=\beta z$ in the prime field. Then $B^2=Q$ and
$$
             U_d=B^{d-1}F(d),\qquad F(d)=\frac{z^d-z^{-d}}{z-z^{-1}}.
$$
The odd function $F$ has period $3k$. Write $p=\varepsilon(1+2kt)$, $3\nmid t$. Modulo $3k$ we have $p^j=\varepsilon^j(1+2kjt)$. Since $e\equiv2\bmod3$, the two factors $F(p^e),F(p^{e-1})$ therefore multiply to $\varepsilon F(1+2k)F(1-2k)$. The powers of $B$ are squares since $p$ is odd. By the difference-of-squares identity,
$$
             F(1+2k)F(1-2k)=1-F(2k)^2
              =1-\frac{U_k^2 V_k^2}{Q^{2k-1}}
              =1+\frac{3Q}{\Delta}=-\frac R\Delta.
$$
As $\Delta U_k^2=-3Q^k$, $\Delta$ has the class of $-3$. Hence $C_{p^e}=U_{p^e}/U_{p^{e-1}}$ has class $\varepsilon\cdot3R$ at every $l$, proving (2).

Under failure only a signed square is possible by [Local words §1](local-words.md), since a return at $p$ would require $p\mid\Delta$. In fact the sign must be positive. For $Q\equiv2\bmod4$, $U_d\equiv-1\bmod4$ for odd $d\ge3$ by the recurrence. For $Q\equiv3\bmod4$, $U_d\equiv1\bmod4$ for $d$ prime to 6, by reduction to the Fibonacci recurrence modulo four after choosing the sign of $P$ to be 1 modulo four. Thus $C_{p^e}\equiv1\bmod4$ in either case.

Equation (2) excludes a square if $\varepsilon=1$ or $C_{3k}>0$. If $\varepsilon=-1$, any $l\equiv3\bmod4$ at ratio order $3^j\mid k$ excludes it too. In that case $p\equiv-1\bmod3^j$, so the ratio of the two $F$ values is $-1$. Every prime $l\equiv3\bmod4$ of $R$ has order 3 by $3\nmid R$ and coprimality. An earlier negative $C_{3^j}$ with $2\le j\le a$ has absolute value 3 modulo four by (1), hence also supplies such a prime. This proves the three assertions.

## 3. Completing the example

For $P=1,Q=50$ we have $R=49$ and $\Delta=-199$. The preceding proof leaves only $2,3,199$. The checker verifies the following finite periods for the bit of $U_{p^e}U_{p^{e-1}}$ by stepping $e$ by three. The tested $U$ values are units.

| Base | First exponent | Test prime | Residues of $p^{e-1}$ modulo $l^2-1$ | Legendre sign |
|---|---:|---:|---|---:|
| 2 | 5 | 17 | 16, 128, 160 | $-1$ |
| 3 | 5 | 13 | 3, 81 | $-1$ |
| 199 | 2 | 17 | 1, 55, 145, 199 | $+1$ |

The period divides $l^2-1$ by distinct nonzero roots. At 2 and 3 no return is possible and the test excludes either sign of a square. At $p=199$ the valuation of $C_{p^e}$ at $p$ is one. Indeed take $A=V_{p^{e-1}}, B=Q^{p^{e-1}}$. Then $A$ is a unit modulo $p$ and $A^2-4B=\Delta U_{p^{e-1}}^2$ is divisible by $p$. Expanding $2^{p-1}C_{p^e}=2^{p-1}U_p(A,B)$ by the binomial formula gives $pA^{p-1}\bmod p^2$ since $p\ge5$. Thus failure forces $\pm199$ times a square, contradicted by $(199/17)=-1$.

Run `python3 check_reachable_jacobi.py` to verify the finite cycles and 5,049 direct comparisons of (1) and (2).
