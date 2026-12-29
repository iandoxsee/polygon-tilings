# Discarding an odd factor of the modulus in the sign test

**Proof draft for review.** A missing witness would impose a parity condition on the signs over an entire orbit. If the orbit is short, we can recover the needed information about the individual signs by separating interval endpoints. This allows some failures of the power-of-two condition in the [quadratic extension argument](sign-extension.md).

Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$, and $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime outside $P^2-4Q$ dividing $U_n$ to odd valuation and no earlier positive-index term.

Take an odd $N$ with at least two distinct prime divisors. Let $q$ be the largest, $M=\operatorname{rad}(N)/q<q$, $L=2^{\omega(M)}$, $e=\operatorname{oddpart}(q-1)$. Choose any divisor $s>1$ of $e$, and let $H$ be the subgroup of order $s$ of $\mathbb F_q^\times$. Assume
$$
 2^j\equiv-1\bmod (e/s)\quad\text{for some }j\ge0,\qquad
 q>\left(\frac{2s^2 L}{\varphi(s)}\right)^{L\varphi(s)}. \tag{1}
$$
The congruence imposes no restriction if $s=e$. Assume also one of the following.

* **Two primes.** $M=p$ is prime and $p^{2s}\not\equiv1\bmod q$.
* **Several primes.** The $sL$ entries $ud\bmod q$, indexed by $u\in H,d\mid M$, are distinct up to sign, and none is twice another up to sign.

**Conclusion.** Each of $N,2N$ has a witness. All positive exponents on the prime factors are allowed. The bound in (1) is large. No assertion is made that one can choose a sufficiently small $s$ for every $q$.

For example $q=26874031$ has $e=3\cdot5\cdot895801$. A power of two equal to $-1$ modulo 3 needs an odd exponent, while modulo 5 it needs an even exponent. But $s=3$ works with $j=223950$, and $q>18^4$. The only odd representatives of the two nonidentity classes of $H$ up to sign are $16314861$ and $10559171$, divisible by 3 and 7 respectively. Hence **every smaller odd prime** $p$ works for this $q$, with arbitrary positive exponents.

![The six distinct denominator steps for p equal to 3, shown up to sign.](small-rotation.svg)

## 1. The orbit equation

For real roots and squarefree $N$ use [the previously cited cases](sign-extension.md#4-completing-the-witness-argument). Suppose now $P^2<4Q$, $N$ nonsquarefree and a witness missing. Let $F$ be the sign vector of the norm of the Lucas factor $A$ down to the real field of conductor $q$, with negative counted as 1. By [the sign calculation](sign-fibers.md#2-two-lists-of-endpoints), for nonzero $x\bmod q$,
$$
 F(x)=\sum_{-k\le i\le k,\ i\equiv x\bmod q}[(i,M)=1]\quad\bmod2
$$
for the relevant cutoff $k$. Suffixes give the same parity since the relative degree is even.

In [§3 of the quadratic extension argument](sign-extension.md#3-how-the-two-signs-are-recovered) first send the sign vector of the conjugate quotient to the cyclic group $\mathbb F_q^\times/H$. Its product with its inverse polynomial is still zero in the binary group algebra because the projection is a ring map preserving inversion. This cyclic group has even order $(q-1)/s$, with odd part $e/s$. By (1) each root of unity of order dividing $e/s$ in characteristic two is conjugate by Frobenius to its inverse. The multiplicity argument there therefore applies unchanged. Projecting further by the involution kills the vector. Since $s$ is odd that involution is the image of negation. By transitivity the resulting zero vector is precisely the difference between any translate of $\sum_{u\in H} F(u^{-1}x)$ and itself. Consequently
$$
 \sum_{u\in H} F(u^{-1}x)=c\qquad(x\ne0) \tag{2}
$$
for a constant bit $c$. Keeping both signs until this step gives constancy even when $(q-1)/s$ has a large power of two.

## 2. Separating the rotations

By inclusion-exclusion modulo two, $F$ is a sum of centered intervals with steps $d\mid M$ and radii $\lfloor k/d\rfloor$, counting repetitions. The formula gives zero at zero too, since $L$ is even and each interval contributes odd parity there. Sum (2) against $X^{2x}$ at each nonidentity $q$th root in $\overline{\mathbb F}_2$. Geometric summation gives
$$
 \sum_{u\in H,\ d\mid M} R(uB_d,uA_d)=c,\quad
 R(b,a)=\frac{X^b+X^{-b}}{X^a+X^{-a}},\quad
 A_d=d,\quad B_d=d(2\lfloor k/d\rfloor+1)\pmod q. \tag{3}
$$
After clearing denominators (3) holds at 1 as well, since at least two denominators occur. Thus exponents evaluated modulo $q$ cancel in pairs, by separability of $X^q-1$.

Here is the adaptation of [the Gaussian lift](quarter-turn.md#2-lift-only-the-coincidences). Use $2L$ independent formal symbols $A_d,B_d$ over $\mathbb Z[\zeta_s]$, evaluating $\zeta_s$ at a generator of $H$ and the symbols as in (3). This is valid since $q\nmid s$ and the generator has exact order $s$. For each cancelling pair form the difference row of its two formal exponents.

Write $f=\varphi(s)$. We bound the average squared length of a row over the $f$ complex embeddings. Before substituting $\zeta_s$, each formal exponent has polynomial entries of degrees less than $s$, with precisely $sL$ nonzero coefficients equal to $\pm1$. Replacing one factor by its numerator trades a coefficient in $A_d$ for one in $B_d$. Thus the coefficient vector of a difference row has squared length at most $4sL$. By Parseval, summing squared lengths over all $s$th roots costs at most $4s^2L$. Restricting to primitive roots gives an average of at most $B=4s^2L/f$. Hadamard's inequality in each embedding followed by arithmetic-geometric mean for each row bounds the absolute norm of any $r$-rowed square minor by $B^{rf/2}$.

Moreover in every row the entries in columns $A_d,B_d$ agree modulo two. Indeed for either exponent before subtraction their sum reduces to $\sum_{j=0}^{s-1}\zeta_s^j$ modulo two. Any $r$ columns include at least $t=\max(0,r-L)$ complete pairs. Subtracting columns gives a factor $2^t$ in the minor. After division by this factor its absolute norm is at most
$$
 B^{rf/2}/2^{tf}\le (B/2)^{Lf}<q
$$
since $B>4$ and $r\le2L$. A nonzero minor therefore stays nonzero upon reduction, since $q$ is odd.

Quotient $\mathbb Q(\zeta_s)^{2L}$ by the row span. Every integral vector killed in this quotient evaluates to zero, by expressing it in independent rows using an invertible pivot minor and Cramer's rule. Evaluation factors through the image lattice of the integral vectors. This is a free abelian group, being finitely generated and torsion free. The formal cancellations give (3) in the fraction field of its Laurent ring over $\overline{\mathbb F}_2$, with $X^a$ denoting a monomial. None of the denominator steps is zero there.

Group the fractions by the rational line of the denominator step. Each group has Laurent polynomial sum. Indeed denominators on distinct lines are coprime, as one sees by extending a primitive lattice generator on one line to a basis. In the resulting coordinate $z$, the factors of its denominators are $z-\omega$ up to units, and a denominator on another line still has distinct monomials on setting $z=\omega$.

In the several-prime case apply [the pole and least exponent argument](return-turn.md#3-separating-all-steps) on each line. For clarity, a nonpolynomial fraction of largest denominator length $b$ on its line would have a pole of order at least $2^{v_2(b)}$ at a primitive root of order the odd part of $b$. An off-line numerator cannot vanish identically there, and an on-line numerator cancelling more than half the denominator's order makes the quotient Laurent. The only smaller length capable of such a pole is $b/2$, excluded by hypothesis. Thus every fraction is Laurent, supported on its line. Every nonconstant one has least positive exponent $b$ or $2b$ on that line by geometric summation. The smallest such exponent cannot cancel by the same hypothesis. Every fraction is therefore constant, including those with $u=1$.

## 3. Two primes need fewer exclusions

Now take $M=p$. The rotations of any one denominator are on distinct rational lines, since multiplication by a nonidentity odd-order root of unity cannot make a nonzero vector a rational multiple of itself. The two families have no common step up to sign by $p^{2s}\ne1\bmod q$. Thus each line has at most two fractions and their denominator lengths are distinct.

Even allowing a ratio of two, each line sum is supported on its line. An off-line numerator has one monomial in each of two distinct nonzero cosets modulo the primitive line. In any such coset the largest participating denominator length $b$ gives a pole of order $2^{1+v_2(b)}$ at a primitive root of order the odd part of $b$. Smaller lengths cannot attain it, and the monomial cannot vanish. This contradicts polynomiality of the line sum. Hence each line sum is constant as distinct lines meet only at zero.

If the line containing $A_1$ is a singleton, rotation permutes the lines and all are singletons. Otherwise it also contains $uA_p$ for some $u\in H$. In either case we have a constant sum of the two fractions corresponding to $A_1,uA_p$ for some $u$. Return to the nonidentity $q$th roots by evaluation, where these denominators do not vanish. A polynomial constant on those roots has constant coefficients off zero after reducing exponents modulo $q$, since subtracting the constant gives a multiple of $1+X+\cdots+X^{q-1}$. Thus the two intervals with steps $1,up$ sum to a constant off zero.

For $u=1$ this gives $F$ constant. For $u\ne1$ use [the two exceptional points argument](quarter-turn.md#4-the-two-exceptional-points) with $up$ in place of $ip$. More explicitly, the two intervals off zero reduce to $f_D(x),f_T((up)^{-1}x)$ with $f_j$ the indicator of $\{\pm1,\ldots,\pm j\}$ and $0\le D,T\le(q-1)/2$. Equality of two nonconstant intervals forces $(up)^2=1$ by sums of squares, impossible. For complementary nonconstant intervals the translation loss calculation there gives $T=1$ or $T=(q-3)/2$. Restoring $p$ in place of $up$ therefore makes $F$ a constant plus the indicator of two distinct opposite-pair classes related by multiplication by $u$. By [the lower unit test](mixed_rigidity.md#1-a-mask-with-two-intervals), pairing with every translate of the signature of $E_3$ would force
$$
 J(x)+J(ux)\ \text{constant},\qquad J(x)=[q/3<(x\bmod q)<2q/3].
$$
Its constant must be zero since the orbit has odd size. But then the complement of $J$, the interval of radius $\lfloor q/3\rfloor$, is invariant under $u$, contradicting its nonzero sum of squares modulo $q$.

## 4. Closing the argument

In both cases $F$ is constant, in the several-prime case by specializing the unrotated terms of (3) alone and using the same polynomial divisibility. From this point [the end of the quadratic extension proof](sign-extension.md#4-completing-the-witness-argument) uses no Frobenius condition. The lower unit test identifies the constant with the old valuation bit. The return exclusion forces it to be zero. Since $q>M$, endpoint separation and the repeated-prime and inverse-slope arguments exclude the remaining cases.

[The finite checks](audit_small_rotation.py) verify the displayed arithmetic and test the interval argument on small examples. Running Python 3.10 or newer tests all independent pairs of interval lengths for primes $q<201$ and $s=3,5,7$ with $s$ dividing $q-1$, imposing the condition on $p$ but ignoring (1). Among 4,031,304 pairs, three nonconstant sums pass both (2) and the translates of $E_3$, all at $(p,q,s)=(17,29,7)$. The pair of lengths $(4,4)$ is the actual cutoff 82 from [the oriented-sign example](oriented.md#3-why-the-projected-data-alone-fall-short). Thus one cannot simply delete the size condition from the interval argument. Retaining the original signs excludes that cutoff.

The proof relies on the linked drafts. Only the underlying [cyclic projection lemma](CyclicSigns.lean) has a Lean check here. The size and collision restrictions still matter to this proof. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
