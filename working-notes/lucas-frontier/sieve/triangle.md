# A three-term cycle using the companion input

**Proof draft.** This refines one case in [the four-term cycle](cycle.md#5-the-coefficient-constraint-removes-five-more-residues). Retain the common square ratio hypothesis, $p\ge13$, $s=-1$, $Q\equiv5\bmod8$, $z=2-P^2/Q$. We have $p\equiv1\bmod6$ and $Q B_i$ is square in $K$. Put $P_0=|P|$.

The following restrictions are necessary.

| $p\bmod120$ | Conclusion |
|---|---|
| $31,49,73,97$ | Impossible |
| $19,43,61,67$ | $P_0\equiv1\bmod4$ |
| $13,37,91,109$ | $P_0\equiv3\bmod4$ |
| $1,7,79,103$ | No further restriction from this test |

In particular, among the classes still allowed in [the all-coefficient corollary](cycle.md#5-the-coefficient-constraint-removes-five-more-residues), this removes the two lifts $151,631\bmod720$. Both reduce to $31\bmod120$ and both are $1\bmod6$, with residues $7,55\bmod144$ respectively. The other sign $s=1$ was already excluded in these two classes. This leaves 22 of the previous 24 candidates, since each of the six mod-144 classes has four invertible lifts modulo 720.

![The rational input lies between the two conjugate values where the unit is negative.](triangle.svg)

## 1. Use a known square at index zero

The extra trace $\eta_0=2$ gives $Q B_0=P^2$. Let $s_0=P_0$, $s_1^2=Q B_1$ and $s_4=\sigma^2 s_1$ with $\sigma$ acting by doubling. These are integral since $1-\eta_i$ is a unit. Put
$$
 V=\frac{(s_0+s_1)(s_1+s_4)(s_4+s_0)}{8},\qquad W=E_2 E_3 E_4 E_5 E_{15}
$$
with units in the [plus-one convention](plus.md#1-two-real-sign-tests). The three differences of squares have common valuation at each odd place, since
$$
 s_i^2-s_j^2=(Q-P_0^2)\frac{\eta_i-\eta_j}{(1-\eta_i)(1-\eta_j)} .
$$
All these trace differences have valuation one over $p$ and are units elsewhere. At any odd place dividing the differences, all three roots are units. Indeed if $P_0$ is divisible there then $Q-P_0^2$ is a unit, and the only possible exception would be over $p$. But $p\nmid P_0$ by the even valuation parity of $D_i$ at $p$ from §5 of the cycle proof. Explicitly, if $p\mid P_0$, $D_i=P^2-Q(2-\eta_i)$ has valuation one. The even sign-change count around the triangle therefore proves that $V$ has even valuation at every odd place.

At an embedding $t=j/p$ where $W<0$, exactly one of $\eta_1,\eta_4$ is greater than one. This is checked in [the audit](audit_triangle.py) by the parity of $\sum_{k\in\{2,3,4,5,15\}}\lfloor kt\rfloor$, using the endpoints of these floors and the cuts with denominators $6,24$. Thus $s_0^2$ lies strictly between $s_1^2$ and $s_4^2$, because the values $1/(1-\eta_i)$ straddle $-1$ and $s_i^2$ is affine in them. In the product of the sums the largest absolute entry dominates twice and $s_0>0$ dominates once. Consequently $V>0$ there and Hilbert reciprocity gives $\operatorname{Tr}(L(W)L(V))=0$.

## 2. Trace computation

Put $x=\eta_1\bmod2$, $A=1/(1+x)$, $a=A+A^2$, $b=a^4$, $H=(s_1-1)/2\bmod2$ and $\epsilon=(P_0-1)/2\bmod2$. Then $H^2+H=1+A$, and the digit $(s_4-1)/2\bmod2$ equals $H^4=H+a$. As in [the four-term cycle](cycle.md#3-an-explicit-real-sign), each average is a unit since the traces remain distinct modulo two. The same edge formula applies with $A_0=1$, since the formula $L(\eta_i-\eta_j)=\eta_j/(\eta_i+\eta_j)$ holds also at index zero. Summing gives
$$
 L(V)=a^2\left(1+\frac{x^4}{x+x^4}+a\right)+(1+a+b)H^2+(a+b)\epsilon .
$$
Use binary polynomials in hexadecimal as in the [earlier residue calculation](plus.md#2-the-trace). With $\lambda=L(W)$ and $g=\mathtt d/\mathtt{1e}$, we have $g^2+g=\lambda(1+a+b)$. Thus under the trace we replace the term with $H^2$ by $g(1+A)$. The result is
$$
 0=\operatorname{Tr}\left(\frac{\mathtt{136}}{\mathtt{395}}+
                \epsilon\frac{\mathtt{3c1}}{\mathtt{f5a}}\right).
$$
The identities are checked over $\mathbb F_2(x)$ in the audit. The denominators are nonzero because they divide the square modulus $\mathtt{4504014}$, whose trace recurrence and coprimality are also checked there.

The [logarithmic derivative computation](plus.md#3-why-the-modulus-is-144) with that modulus has period 240 in the trace recurrence, giving period 480 in $p$. The audit checks all such residues with $p\equiv1\bmod6$ and $5\nmid p$ and verifies that the two bits descend to modulus 120. They are $(1,0),(0,1),(1,1),(0,0)$ in the order of the rows in the table.

Run `python3 audit_triangle.py` alongside the one-unit and plus-one audits. The new argument has no Lean certification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
