# A descent for the returning prime and a rotation of several intervals

**Proof draft for independent review.** Take coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$, $P^2<4Q$, and put $U_0=0$, $U_1=1$, $U_{n+2}=PU_{n+1}-QU_n$. A witness is a prime outside the discriminant first dividing $U$ at the indicated positive index and occurring to odd order.

Write $n=N$ or $2N$, where $N$ is odd, has at least two distinct prime factors and is **not squarefree**. Let $q$ be its largest prime and set
$$
 h=\operatorname{rad}(N)/q,\qquad L=2^{\omega(h)}.
$$
Suppose $q$ divides the homogeneous cyclotomic factor $C_n=\Phi_n(\alpha,\beta)$ to odd order, with $\alpha,\beta$ the characteristic roots. Suppose also that $-1$ is a power of 2 modulo the odd part of $q-1$, with no restriction when that odd part is one. Then there is a witness if
$$
 q\equiv7\bmod8 \qquad\text{or}\qquad q>(8L)^{2L}.
$$

This is a criterion for the **returning prime** case. The [quadratic extension](sign-extension.md) removes the size condition by a different method. We keep this proof for its elementary descent on the possible ratios of interval steps. The size bound in the second branch is large, but depends only on the number of distinct other primes. Their sizes and exponents are unrestricted. When every prime of $N$ repeats, the earlier [square exclusion](squareful.md) makes this a criterion for the full witness problem at that index.

The proof extends [the quarter-turn argument](quarter-turn.md) from two interval steps to many. A possible coincidence of steps differing by a factor of two is troublesome both at the poles and at the center of the resulting Laurent polynomials. The arithmetic of a returning prime excludes this coincidence by an elementary descent.

![The two ways to reduce a hypothetical pair of steps.](return-turn.svg)

## 1. A forbidden ratio

For positive odd $d,e$, suppose $q$ is prime and $q\equiv1\bmod 8\operatorname{lcm}(d,e)$. Then
$$
 q\nmid d^2+4e^2.
$$
Indeed remove the common divisor of $d,e$, a unit modulo $q$. For the resulting pair the congruence gives $q=8Ade+1$ with $A\ge1$. Divisibility would give a positive integer $K$ satisfying
$$
 d^2+4e^2=K(8Ade+1). \tag{1}
$$
Fix $A,K$ and choose a positive odd solution minimizing $d+e$. We no longer require that $8Ade+1$ be prime. Viewed as a quadratic in either variable, (1) gives alternative roots
$$
 d'=8AKe-d,\qquad e'=2AKd-e .
$$
Both are odd and positive. Otherwise $d>8AKe$ would give $K=d(d-8AKe)+4e^2>d>K$, or $e>2AKd$ would give $K=4e(e-2AKd)+d^2>e>K$. Minimality now implies $d\le4AKe$ and $e\le AKd$. Thus $d^2+4e^2\le8AKde$, contradicting (1).

In particular when $q\equiv1\bmod 8h$ and $i^2=-1\bmod q$, the steps
$$
 d,\ id\qquad(d\mid h)
$$
are distinct up to sign. Within either family this is immediate, and across families it follows by the same descent for $d^2+e^2=K(8Ade+1)$ using the replacements $8AKe-d,8AKd-e$ and the same positivity argument. Minimality now gives $d\le4AKe$ and $e\le4AKd$, again impossible. No two steps differ by a factor of two up to sign. Across families this is the result just proved, and within either family use oddness and $2h<q/2$.

## 2. How the return forces a symmetry

Assume no witness. By [the order calculation](compression.md#arithmetic-inputs), $C_n=\epsilon q z^2$ for $\epsilon=\pm1$. Write $s=N/(hq)>1$. At two the characteristic polynomial has an odd and an even root by simple lifting. The identity $C_n=\Phi_{hq}(\alpha^s,\pm\beta^s)$, with minus for $2N$, gives $C_n\equiv1\bmod8$ since $s\ge3$ and the odd root occurs with even exponent. Thus $q\equiv\epsilon\bmod8$. As in [the return congruence](return-support.md#1-a-return-fixes-the-residue), each odd prime dividing $4Q-P^2$ sees the nonzero square $(P/2)^{\varphi(n)}$ in $C_n$ by equality of the roots and $\Phi_n(1)=1$. Reciprocity makes each such prime a square modulo $q$, so $(\Delta/q)=\epsilon$. The reduced root ratio has order $n/q^{v_q(n)}$ dividing $q-\epsilon$. Hence
$$
 q\equiv\epsilon\bmod8h .
$$

Let $G=\mathbb F_q^\times/\{\pm1\}$. Use the relative norm to conductor $q$ from [the pairing at conductor $q$](quarter-turn.md#1-a-pairing-at-conductor-q). Its signs at $x\in G$ are
$$
 F(x)=\sum_{\substack{-k\le j\le k\\j\equiv x\bmod q}}[(j,h)=1]\pmod2,\qquad 0\le k<N/2 .
$$
The same pairing applies verbatim. The relative degree is even since $h>1$. Removing one repeated prime still leaves a multiple of $q$, so the norm is one modulo four. Its only odd valuation is at the unique place over $q$, where the local conjugate quotient is a square. Hence $Y=F+\mathbf1$ is orthogonal to all translates of the circular unit signatures and has zero multiplicative autocorrelation. By the power-of-two hypothesis, §1 of that proof gives $Y=0$ for $\epsilon=-1$, and $F(ix)=F(x)$ for $\epsilon=1$.

In either branch $F$ cannot be constant. Indeed the zero vector fails the signature condition by the odd weight of the signature for an odd lift of a primitive root. The constant one is excluded by [the periodic word argument](windows.md#2-a-cutoff-has-few-changes-of-formula). Explicitly on $1\le x<q$ the allowed integers $j=x+tq$ use a fixed range of $t$ on each of at most three intervals. Since $q\ge8h-1$ one interval contains $h$ consecutive positions. Each fixed $t$ contributes $\varphi(h)$ ones there, an even number. This contradicts the odd length $h$ of the block.

## 3. Separating all steps

It remains to treat $\epsilon=1$. Set $F(0)=0$. By inclusion-exclusion over the divisors $d\mid h$, $F$ is a sum modulo two of centered intervals with step $d$ and half-length $\lfloor k/d\rfloor$, allowing repetitions. The expression is valid at zero as well since each interval contributes once modulo two there and $L$ is even. Fourier summation of $F(x)+F(i^{-1}x)$ against $X^{2x}$ gives
$$
 \sum_{d\mid h}\left(R(U_d,d)+R(iU_d,id)\right)=0,\qquad
 R(u,v)=\frac{X^u+X^{-u}}{X^v+X^{-v}},\qquad U_d=d(2\lfloor k/d\rfloor+1)
$$
at all nonidentity $q$th roots over $\overline{\mathbb F}_2$.

Apply [the Gaussian lift](quarter-turn.md#2-lift-only-the-coincidences) to the $2L$ symbols $U_d,d$, with separate formal basis vectors even if some evaluated values coincide. Each exponent after clearing the denominators has length $\sqrt{2L}$, so each difference row has length at most $2\sqrt{2L}$. Every nonzero minor therefore has squared absolute value at most $(8L)^{2L}<q$ by Hadamard. It remains nonzero upon reduction. As in the linked proof, evaluation factors through the free abelian lattice in the quotient by the difference rows. The rational identity holds over the Laurent ring of that lattice, after passing to fractions. The distinctions and exclusions in §1 persist since an equality in the lattice would give one modulo $q$.

Group the fractions by rational line of the denominator step. On each line choose a primitive generator $W$ and write $z=X^W$. The group sum is Laurent polynomial since distinct lines have coprime denominators, as in the [two-step proof](quarter-turn.md#3-separate-the-lines).

In fact **each fraction is Laurent polynomial**. Otherwise choose a nonpolynomial fraction with largest denominator length $b$ on its line, so the denominator is $z^b+z^{-b}$. Write $b=2^v c$ with $c$ odd. At a primitive $c$th root the denominator has order $M=2^{v+1}$. The numerator can only cancel at most $M/2$ of this order. Indeed an off-line numerator does not vanish identically there. An on-line numerator $z^a+z^{-a}$ with $a>0$ vanishes only if $c\mid a$, and then to order $2^{1+v_2(a)}$. An order at least $M$ would imply $b\mid a$ and polynomiality. The zero numerator is already polynomial. Among smaller denominator lengths only $b/2$ could attain even $M/2$ at this root, since the length must be divisible by $c$ and by the requisite power of two. That ratio is forbidden. The pole cannot cancel.

Each nonconstant fraction thus has the form
$$
 \frac{z^{tb}+z^{-tb}}{z^b+z^{-b}}
 =z^{(t-1)b}+z^{(t-3)b}+\cdots+z^{-(t-1)b},\qquad t\ge2.
$$
In a given line its least positive exponent is $b$ or $2b$. All such least positive exponents are distinct by §1. The smallest one cannot cancel, even across different lines, so all fractions are constant. Specialize the unrotated terms alone back to the nonidentity roots. The Fourier polynomial of $F$ is constant there, so its coefficients are constant away from zero after subtracting the constant and using divisibility by $1+X+\cdots+X^{q-1}$. This contradicts §2.

The [small check](audit_return_turn.py) illustrates the descent and the interval obstruction independently of the large bound. The proof still depends on the linked arithmetic and lifting steps. It has no end-to-end Lean verification or claim of priority. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
