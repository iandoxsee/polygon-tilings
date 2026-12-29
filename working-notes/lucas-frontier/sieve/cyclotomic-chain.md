# The cyclotomic factor at two kinds of test primes

The [neighboring-index proof](four-complex.md) uses the same integer in two ways. Its residue modulo eight excludes both signs of a square. At primes of nearby Lucas values it has to be a nonzero square, which constrains the prime that could have returned from an earlier term. These are separate assertions. The second needs a divisibility condition on the index.

![For P=3 and Q=20 the factor at 21 is 5 mod 8 and 15 mod 17, a square.](cyclotomic-chain.svg)

For example, the recurrence $U_{i+2}=3U_{i+1}-20U_i$ gives $U_3=-11$, $U_7=6229$ and $U_{21}=6759515763781$. The diagram uses the factor at $21=3\cdot7$. The second test uses $17\mid V_3$ and $3\mid (7-1)/2$. This example illustrates the tests without assuming the absence of a witness.

## Which integer?

Let $x+y=P$, $xy=Q$ and $V_i=x^i+y^i$. For $n>2$, put $2a=\varphi(n)$ and $c_i=[X^i]\Phi_n(X)$. Pairing the coefficients at $i$ and $2a-i$ gives

$$
 C_n=c_aQ^a+\sum_{i=0}^{a-1} c_i Q^i V_{2a-2i}
     =\sum_{i=0}^{2a} c_i x^i y^{2a-i}.
$$

The first expression is integral by the recurrence. The second makes sense even in a ring with zero divisors. [CyclotomicValue.lean](CyclotomicValue.lean) proves their equality over every commutative ring in the stated universe. [CyclotomicQuotient.lean](CyclotomicQuotient.lean) proves the needed reciprocity by reversing the geometric sum and cancelling the factors with smaller indices.

## Two Lean theorems

**Modulo eight.** For odd $P$, $Q\equiv4\bmod 8$ and every squarefree $n>2$, $C_n\equiv5\bmod8$. Substitute $x=4$, $y=P-4$. Since $y^2=1$ and $4y=4$, this reduces to $\Phi_n(4)=5$ in $\mathbb Z/8$. The proof in [CyclotomicChain.lean](CyclotomicChain.lean) uses $\Phi_{dp}(4)\Phi_d(4)=\Phi_d(4^p)$ for $p$ prime, $p\nmid d$. If $d>1$, the right side equals $1$ and induction gives $\Phi_d(4)=5$, its own inverse. For $d=1$ the geometric sum gives $5$ directly.

**Odd primes away from $H$.** Let $P,Q$ be coprime integers, $H>2$, $q$ an odd prime with $q\nmid H$, and

$$
 H\mid j,\qquad \{2j,2k\}=\{q-1,q+1\}.
$$

For every odd prime $\ell\nmid H$ dividing any of $Q,P,V_j,V_k,U_k$, the integer $C_{Hq}$ is a nonzero square modulo $\ell$. This conclusion needs neither squarefreeness of $H$ nor a sign or congruence hypothesis on the coefficients.

If $\ell\mid Q$, use the roots $0,P$. Otherwise work in an algebraic closure of the prime field with $x=gy$, $y\ne0$. At a prime of $P$, $g=-1$. A prime of $V_i$ gives $g^i=-1$ and a prime of $U_k$ gives $g^k=1$. These alternatives imply $g^{q-1}=1$ or $g^{q+1}=1$. None permits order $H$. Indeed $H\mid j$ excludes $g^j=-1$ for a root of order $H$, and $H\mid 2k$ would give $H\mid2$ since $j,k$ are consecutive.

Thus $\Phi_H(g)\ne0$ by the primitive-root criterion. In

$$
 \Phi_{Hq}(g)=\frac{\Phi_H(g^q)}{\Phi_H(g)}
$$

the quotient is $1$ or $g^{-\varphi(H)}$ by reciprocity. Multiplication by $y^{\varphi(Hq)}$ gives $Q^{\varphi(Hq)/2}$ in either case. This is a square **in the prime field itself**, since $\varphi(H)$ and $q-1$ are even. See [CyclotomicResidue.lean](CyclotomicResidue.lean) and [CyclotomicLocal.lean](CyclotomicLocal.lean).

## Scope and reproduction

The same file handles the remaining odd primes of $H$ **assuming** $\gcd(C_{Hq},H)=1$ and the signed square class $C_{Hq}=e q z^2$ with $e=\pm1$ and $2j=q-e$. Indeed $eq\equiv1\bmod H$. It also proves $q\mid U_j$ when the reduced root ratio has order $H$ and $H\mid j$.

These are inputs to the [earlier Lean package](four-neighbors.md). A full proof still needs to derive the signed square class, coprimality, order, sign restrictions and $H\mid j$ from failure of a witness, and connect the local tests to the earlier contradiction including parity and nonvanishing. The files use the project convention of passing $-Q$ as the second recurrence argument.

Run `bash verify_cyclotomic_chain.sh` from this directory with the pinned Lean project. The [recorded output](cyclotomic-chain.txt) lists the types and axioms checked by [CyclotomicChecks.lean](CyclotomicChecks.lean). The check uses mathlib's cyclotomic expansion and primitive-root theorems. No novelty claim is intended for these identities.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, exposition and formalization.
