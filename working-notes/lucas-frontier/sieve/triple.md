# Why the cofactor must contain 3

**Proposed theorem.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$ and $\Delta=P^2-4Q<0$. Let $n$ be squarefree with at least two odd prime factors. Write $n=2^b hq$, where $q$ is its largest prime and $h$ is odd. If $3\nmid h$, the Lucas term $U_n$ has a prime outside $\Delta$ which occurs to odd order and divides no earlier positive-index term.

This removes all such squarefree indices prime to 3, with no bound on the sizes or number of prime factors. The proof uses the [squarefree discriminant argument](sqfree.md), independently of the linear conjecture.

![The two quotients are ordered, but the required signs would put them in the opposite order.](triple.svg)

**Update.** The [doubled-exponent comparison](shifted-jacobi.md) uses this theorem to handle all products of three distinct odd primes and their doubles, subject to the indicated inputs.

## The idea

When $3\nmid h$, reduction modulo 3 forces a multiple of 3 in a neighboring integer. This makes the same character test available on **both** quotients
$$
 X=\frac{V_{3h}}{V_h}=V_h^2-3Q^h,\qquad
 Y=\frac{U_{3h}}{U_h}=V_h^2-Q^h.
$$
One quotient alone gives an angle restriction. Together they give an impossible order of signs. Here $V_i=\alpha^i+\beta^i$ and $U_i=(\alpha^i-\beta^i)/(\alpha-\beta)$ for the two roots of $x^2-Px+Q$.

## Proof

Suppose there is no witness. Write $H=2^bh$ and $e=-(-1)^{(q-1)/2}$. By [§§1–3](sqfree.md#1-the-cyclotomic-factor), $q>h$, the ratio $\alpha/\beta$ has order $H$ modulo $q$, $2h\mid q-e$, and $(Q/q)=(-1)^b$. In particular $q\nmid Q\Delta$. We use the following consequence of the same argument. For an odd prime $\ell\ne q$,
$$
 (\ell/q)=\chi_4(\ell),\qquad \chi_4(t)=(-1)^{(t-1)/2}, \tag{1}
$$
whenever $\ell\mid hQ\Delta$, or the reduced ratio is defined and has order dividing one of $q\pm1$ and different from $H$. Equivalently $eq$ is a nonzero square modulo such a prime. Orders are taken in a residue field containing the roots.

**First use 3 itself.** Assume $3\nmid h$, so $h\ge5$. Either $3\mid Q\Delta$, or the ratio modulo 3 has order dividing 2 or 4 by Frobenius. This order differs from $H$ and divides one of $q\pm1$. Thus (1) applies and $eq\equiv1\bmod3$. In particular $3\mid(q-e)/(2h)$. If $e=1$, [§§3–4](sqfree.md#3-testing-more-integers) require all prime factors of this quotient to be $1\bmod4$, impossible. We are left with
$$
 q\equiv1\bmod4,\quad 6h\mid q+1,\quad (3/q)=-1 .
$$

**Now use the two quotients.** The displayed formulas for $X,Y$ follow from factoring the sum and difference of two cubes. Both are $1\bmod4$ since $Q$ is even, $h\ge5$, and $V_h$ is odd by its recurrence. For each odd prime $\ell$ dividing $XY$, the ratio, when defined with distinct roots, has order dividing $6h$ because
$$
 XY=U_{6h}/U_{2h}.
$$
Could the order be exactly $H$? Then the $2h$-th powers of the roots agree and are units. The polynomial quotient
$$
 \alpha^{4h}+\alpha^{2h}\beta^{2h}+\beta^{4h}
$$
reduces to $3\beta^{4h}$, so $\ell=3$. This also excludes $\ell=q$. We already know (1) at 3. Primes dividing $Q\Delta$ are covered directly. Thus every prime of $XY$ satisfies (1).

As $(-1/q)=1$, an odd integer $Z$ with these prime factors and $Z\equiv1\bmod4$ has
$$
 (Z/q)=(|Z|/q)=\chi_4(|Z|)=\operatorname{sgn} Z .
$$
This is where the signs enter. Neither quotient vanishes, as is also clear from the following residues.

| $b$ | Ratio to power $h$ modulo $q$ | $V_h^2\bmod q$ | $X\bmod q$ | $Y\bmod q$ | $(Q^h/q)$ |
|---|---:|---:|---:|---:|---:|
| 0 | $1$ | $4Q^h$ | $Q^h$ | $3Q^h$ | $1$ |
| 1 | $-1$ | $0$ | $-3Q^h$ | $-Q^h$ | $-1$ |

Since $h$ is odd, the last column follows from $(Q/q)=(-1)^b$. In either row $(X/q)=1$ and $(Y/q)=-1$. Thus $X>0>Y$, contradicting $Y-X=2Q^h>0$.

## One more restriction when 3 is present

Suppose $h=3m$ with $m>1$, $q\equiv1\bmod4$ and $D=(q+1)/(2h)$, necessarily odd. Write $\theta=\arccos(|P|/(2\sqrt Q))$, $\xi=\theta$ for $b=0$ and $\xi=\pi/2-\theta$ for $b=1$. If a witness is absent, then

$$
 \operatorname{sgn}\frac{\sin(h\xi)}{\cos(m\xi)}=-\chi_4(D). \tag{2}
$$

In particular, for the actual cutoff $a=\lfloor h\xi/\pi\rfloor$, a residue $0\bmod3$ requires $D\equiv3\bmod4$ and a residue $2\bmod3$ requires $D\equiv1\bmod4$. Indeed the sign on the left is respectively positive or negative on those two intervals, repeating after a shift by $3\pi$ in $h\xi$. The [level at 3](split3.md) separately excludes $a\equiv1\bmod3$.

**Derivation.** Take $P>0$ without loss, and put $W_i=V_i$ for $b=0$ or $U_i$ for $b=1$. Both $W_{Dh}/W_h$ and $W_h/W_m$ are odd integers congruent to 1 modulo 4. These are polynomial quotients since $D$ and 3 are odd. For odd indices at least 3 the terms in each sequence have constant residue modulo 4, by lifting the roots as in [§4](sqfree.md#4-two-adjacent-exponents). All prime factors of the quotients satisfy (1). Indeed the ratio at a prime of the numerator outside $Q\Delta$ has order dividing $2Dh=q+1$, and order $H$ is impossible. A ratio of order $H$ has $h$-th power $(-1)^b$, the opposite of what is needed for the numerator to vanish. This also excludes $q$ itself.

At $q$ the first quotient equals $\beta^{h(D-1)}$ in the residue field, since the $h$-th power of the ratio is unchanged on raising it to $D$. Its character is $(-1)^{b(D-1)/2}$ by $\beta^{q-1}=\alpha/\beta$ there. Thus
$$
 \operatorname{sgn}\frac{\cos(Dh\xi)}{\cos(h\xi)}=1 .
$$
For $b=1$ the factor $\chi_4(D)$ cancels on reflecting $\sin(i\theta)=\chi_4(i)\cos(i\xi)$ at odd $i$. By the [multiple-index sign test](sqfree.md#3-testing-more-integers) at $r=D$ we also have
$$
 \operatorname{sgn}\frac{\sin(Dh\xi)}{\sin(h\xi)}=\chi_4(D).
$$
For $b=1$ use the double-angle identity and the cosine sign just obtained.

At $q$ the $m$-th power of the ratio has order 3 or 6, respectively. Hence $V_m^2$ is $Q^m$ or $3Q^m$ modulo $q$. Our second quotient therefore reduces to $-2Q^m$ or $2Q^m$. Taking characters and again reflecting for $b=1$ gives
$$
 \operatorname{sgn}\frac{\cos(h\xi)}{\cos(m\xi)}=(2/q).
$$
Finally [the adjacent-angle test](sqfree.md#4-two-adjacent-exponents) gives $\operatorname{sgn}\cot(Dh\xi)=-(2/q)$, since $Dh=(q+1)/2$. Multiplication proves (2).

## Checks

[Lean](PairTriple.lean) checks the two residue-field calculations and the ordered-sign contradiction given the individual prime-divisor tests and residue inputs. [TripleTransfer](TripleTransfer.lean) and [TripleSquare](TripleSquare.lean) now prove the divisibility conclusions in both branches from the signed exceptional square, the local nonzero-square criterion, order and divisibility at $q$, and the character of $Q$. In the $q\equiv3\bmod4$ branch one can also apply (1) to $XY$ directly. If $3\mid(q-1)/(2h)$ then the same order argument gives (1) at all its prime divisors. Since $XY\equiv1\bmod4$, (1) gives $(XY/q)=1$ even for negative $XY$, whereas $XY\equiv3(Q^h)^2\bmod q$ gives $-1$. The upstream deductions from a missing witness and (2) remain on paper. [Axiom report](heights-lean.txt). The [independent recurrence audit](audit_triple.py) tested 4,209 examples per value of $b$ with $q\le1000$ and $6h\mid q+1$. It computes the quotients from integer recurrence terms and verifies that at least one of the required character identities fails, without assuming the table. A separate check tests (2) on 2,828 rational angle and parameter choices satisfying the input sign conditions.

~~~sh
python3 -B audit_triple.py
bash verify_heights.sh | diff - heights-lean.txt
~~~

## What remains

The same proof forbids $3\mid(q-e)/(2h)$ even if $3\mid h$. In that case (1) at 3 holds because $3\mid h$, and the proof starting from the divisibility of the quotient is unchanged, with $h\ge3$ sufficient. Hence in any failure $q-e$ has exactly one factor of 3, since $h$ is squarefree.

The [new comparison](shifted-jacobi.md) handles composite $h$ with just two prime divisors. For more prime divisors one possible route is to retain a pair **$3s$**. The case $h=15$ is covered by the [earlier calculation](bridge.md). When $15\mid h$ and $h>15$, take another prime $s>5$. For prime $h$ see the [two-prime draft](transport.md) with its stated small exceptions. The remaining linear question and formal scope are in [the overview](dual.md). This argument does not decide the separate linear conjecture for pairs avoiding 3.

Research draft for independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, verification and exposition.
