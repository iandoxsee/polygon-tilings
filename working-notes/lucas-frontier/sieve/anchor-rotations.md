# No short relation among the rotated differences

**Proof draft for independent review.** Keep the hypotheses and conclusion of [reading both exponents at the larger prime](larger-digit.md), except for its list of three alternative signature and order tests at $q$. Write $h=(q-1)/2$. Assume $5p\not\equiv\pm1\bmod q$. Each new condition below suffices in place of that list.

* $q>12^8$ and the [signature period](sparse-steps.md#2-the-period-from-a-single-prime) is at most $h/5$. Section 4 also allows any proper period for sufficiently large $q$.
* For some divisor $r>1$ of $h$ we have $q>(72r)^{2r}$ and a power of two is $-1$ modulo $h/r$. Require also $p^r\not\equiv\pm u^{\pm r}\pmod q$ for $u=2,5$.

The second condition requires no signature calculation. It permits a failed inversion test modulo $h$ itself. For example $p=7$, $q=170000000000959$, $r=3$ satisfy the hypotheses. Modulo both $h$ and $h/3$ the order of two is $3455284552860$. The halfway power equals $h/3-1$ modulo $h$, so only the smaller modulus passes. We make no claim about the signature span at this $q$.

The key is a cancellation particular to thirds and sixths. In an additive Fourier calculation the rational reference contributes a second numerator with a *fixed ratio* to the denominator step. When such a fraction is a Laurent polynomial its first positive exponent has only two possibilities.

![Two possible first exponents for each rational reference](anchor-rotations.svg)

## 1. The relation we need

Take $d=3$ or $6$, $s=\lfloor q/d\rfloor$. On opposite pairs modulo $q$ let $f_j$ indicate the first $j$ pairs. A sum of rotated differences
$$
   \sum_{i=1}^k (f_{j_i}+f_s)(x/b_i)=0
   \qquad(x\ne0)
$$
with $0\le j_i\le h$, $b_i$ nonzero and distinct up to sign, with no one twice or five times another up to sign, forces **every** $j_i=s$ whenever $q>(36k)^k$.

The method builds on [six symmetries](six-symmetries.md#2-lifting-four-fractions). Write $P_c=X^c+X^{-c}$. Include zero in every interval, which preserves each difference. Sum against $X^{6x}$ at any nonidentity $q$th root of unity in the algebraic closure of the binary field. The geometric sums give
$$
        \sum_i \frac{P_{c_i}+P_{a b_i}}{P_{3b_i}}=0,\qquad
        c_i=3(2j_i+1)b_i,\qquad
        a=1\ (d=3),\quad a=2\ (d=6).
$$
Indeed $3(2s+1)\equiv\pm a\bmod q$. Clearing denominators gives zero also at $1$. Since $X^q-1$ is separable, exponents in this expression pair by equality modulo $q$.

Give the $2k$ arguments $b_i,c_i$ independent formal basis vectors over the rationals. Each term of the cleared expression uses one numerator and the other $k-1$ denominator factors. Its exponent vector has length at most $3\sqrt k$. Quotient by the span of the differences of paired exponents. Every integral vector killed by this quotient evaluates to zero modulo $q$. Indeed a nonzero pivot minor of the difference rows has absolute value at most $(6\sqrt k)^{2k}<q$ by Hadamard, so Cramer's rule expresses such a vector using coefficients with invertible denominators modulo $q$.

The image lattice is free abelian. In its Laurent ring over the algebraic closure the paired terms cancel, so the displayed fractions again sum to zero in its fraction field. The denominator vectors are still nonzero, distinct up to sign and free of ratios two and five up to sign, by evaluation.

## 2. The first exponent cannot cancel

Group fractions according to the rational line of the denominator vector. Each line sum is Laurent polynomial. In fact extend a primitive generator of this line to a lattice basis and call its variable $z$. Denominators on the line have only factors $z-\xi$ up to units. No denominator off this line vanishes identically on setting $z=\xi$.

Use positive lengths $b$ along this line. Every numerator vector $c$ is on the line as well. Otherwise in a nonzero coset modulo the line choose the largest $b$ contributing there. The numerator contributes just a monomial in that coset, since $c$ and $-c$ have different images. At a primitive root of order the odd part of $3b$, the pole has order $2^{1+\nu_2(b)}$. A smaller positive length $b'$ can have a pole there only if the odd part of $b$ divides $b'$, in which case $\nu_2(b')<\nu_2(b)$. Thus the pole cannot cancel.

Now consider the largest remaining $b$ on the line, taking $c$ as an integer length. Factor the numerator and denominator, up to Laurent monomials, as
$$
 (1+z^{c-ab})(1+z^{c+ab}),\qquad (1+z^{3b})^2.
$$
At the same primitive root at most one numerator factor vanishes since the odd part of $3b$ does not divide $2ab$. A pole if present has order at least $2^{\nu_2(b)}$. The only shorter length with a possible pole this large is $b/2$, forbidden by hypothesis. Thus the fraction is Laurent polynomial and can be removed before proceeding to the next largest length.

In particular $c\equiv\pm ab\bmod 6b$, since one of $c\pm ab$ must have the full odd part of $3b$ and be divisible by $2^{1+\nu_2(b)}$. If $|c|=ab$ the fraction is zero. Otherwise $|c|=6nb\pm ab$ with $n\ge1$. The quotient equals
$$
   \sum_{u=1}^n P_{(6u-3\pm a)b}
$$
by telescoping after multiplication by $P_{3b}$. Its least positive exponent is $(3\pm a)b$. Thus two different lengths can share their first positive exponent only at ratio two or five. On any line with nonzero terms the smallest positive exponent cannot cancel. All fractions vanish. By evaluation, $3(2j_i+1)\equiv\pm3(2s+1)\bmod q$. Both odd representatives are between one and $q$, so $j_i=s$.

## 3. Why either condition suffices

A missing witness gives the [projected difference](larger-digit.md#1-what-survives-projection)
$$
   Y(x)= (f_I+f_s)(x)+(f_J+f_s)(x/p).
$$
The two steps $1,p$ are distinct up to sign and avoid the forbidden ratios. This uses the exclusion of twins and $q\ne2p\pm1$ as in that proof, and our restriction on $5p$.

In the first case $Y$ has a subgroup $H$ of symmetries on opposite pairs of size at least five by the period calculation. Choose $w\in H$ outside
$$
    T\cup pT\cup p^{-1}T,\qquad T=\{1,2,1/2,5,1/5\}
$$
in that group. Put $l=|H|$, which is odd. For $l>15$ counting suffices. For $l=5$ no two members of $T$ lie in the same coset of $H$ since their ratio has numerator and denominator at most 25 and $25^5+1<q$. Thus only three classes are forbidden. For $l=7,9,11$ the group contains neither $2$ nor $5$ since $5^{11}+1<q$. Also $1,2,1/2$ lie in distinct cosets because $l$ is odd. Hence at most $1+3+3=7$ classes are forbidden. At $l=7$ there are at most $1+2+2$ since $5,1/5$ are in distinct cosets too. For $l=13,15$ the same three distinct cosets of $1,2,1/2$ suffice since $2^{15}+1<q$, so each of the three sets excludes at most three classes. Now $Y(x)+Y(x/w)=0$ has four separated steps. Section 1 gives $I=J=s$.

In the second case let $H$ be the subgroup of order $r$. The autocorrelation of $Y$ vanishes by the [norm pairing](anchored-powers.md#1-from-a-missing-witness-to-equal-sets). Sum $Y$ over cosets of $H$. The projected word still has zero autocorrelation by summing over the kernel. Its cyclic group has odd order $h/r$. Inversion acts on its binary group algebra as a power of Frobenius by hypothesis. The word multiplied by its inverse word is zero, so it is nilpotent and hence zero since $X^{h/r}-1$ is squarefree. Therefore
$$
                \sum_{u\in H} Y(x/u)=0.
$$
These $2r$ steps are separated. Indeed $2$ and $5$ are outside $H$ by the bound on $q$, and $p$ cannot belong to $H$ since the group it generates contains 2. The other exclusions follow by raising to power $r$. Section 1 gives $I=J=s$ again.

This proves $Y=0$ in both cases, the precise input required for [the remaining crossing argument](larger-digit.md#2-the-leading-digit-without-a-lower-lift). All subsequent hypotheses there remain in force, including exponent at least two on $q$ and the size bounds relative to $Q$.

The large size assumptions and the possible failure of both conditions remain real limitations. The [script](audit_anchor_rotations.py) checks the example and telescoping identity, and tests the separation statement at small primes. Among 7,626 tests for two steps below 300, five counterexamples appear if the size bound is deleted, the last at $q=73$, step 27 and $d=6$. These are failures of the combinatorial claim without its bound. No full Lean check or priority claim is made. Ian Doxsee used Astra 6.3 extensively.

## 4. Even one nonidentity symmetry for sufficiently large q

In the first alternative replace $q>12^8$ and $t_q\le h/5$ by
$$
                 q>75\cdot12^{16},\qquad t_q<h .
$$
Indeed any single nonidentity symmetry on opposite pairs suffices at this threshold. Take $H$ to be the group of available symmetries. The only remaining order is three since $h$ is odd. Take a generator $w$ represented by a primitive cube root, choosing the sign accordingly. If the four steps $1,w,p,pw$ are separated, §1 applies directly. Otherwise, since $w$ is neither 2 nor 5 up to sign or inversion and $p$ cannot lie in $H$, we may choose the generator so that $p=u w$ up to sign with $u=2,1/2,5,1/5$.

Use the same four-fraction lift as in §1 up to the construction of the lattice, which needs no separation. In this lift, if two step vectors lie on a common rational line, the ratio of their residues is a rational number modulo $q$ with numerator and denominator of magnitude at most $12^8$. To see this, take independent difference rows and append the two coordinate vectors for the steps. Each alone increases rank by one because its residue is nonzero. Together they give just one rank increase. Choose columns witnessing that rank and take the row relation by signed maximal minors on these columns. It holds on all columns by equality of ranks. Both step coefficients are nonzero and bounded by $12^8$ by Hadamard, and the difference rows vanish on evaluation.

The steps are now $1,w,uw,uw^2$. Neither $1$ nor $uw^2$ can lie on a line with any other step. Such a ratio would express a primitive cube root as $A/B\bmod q$ with $0<|A|,|B|\le5\cdot12^8$. But $q$ would then divide the positive integer $A^2+AB+B^2\le75\cdot12^{16}$. Thus each of those two lines contains a single fraction. By §2 it is Laurent polynomial. Its positive powers cannot cancel against any other line, so it vanishes. These two fractions involve $I$ and $J$ respectively, giving $I=J=s$.

All three alternatives supply exactly the same projection $Y=0$. They can therefore also replace the three original tests at $q$ in [the single larger prime argument](short-anchor.md), with its other conditions unchanged. This still leaves a trivial symmetry group and a failed smaller-modulus inversion test as a genuine obstruction to the method.

[AnchorArithmetic.lean](AnchorArithmetic.lean) verifies the exclusion of a small rational representative of a primitive cube root in §4. It does not verify the lattice lift or the pole calculation.
