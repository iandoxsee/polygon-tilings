# The ratio two collision at twin primes

**Proof draft for review.** Take odd coprime $P,Q$ with $P^2<4Q$ and nontorsion ratio of the two characteristic roots. For $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$, a witness at $n$ is a prime outside the discriminant first dividing the sequence there, to odd valuation.

Let $p,q=p+2$ be sufficiently large twin primes. Choose **either** prime $t$, and write $u$ for the other. Put $(t-1)/2=2^v e$ with $e$ odd. Choose $r\mid e$ such that a power of two equals $-1$ modulo $e/r$, allowing modulus one. Put $l=r$ when $v=0$ and $l=2r$ otherwise. Assume
$$
               t>\big(2(12\sqrt l)^{3l}\big)^{2l}.               \tag{1}
$$
There is a witness at $pq$ and $2pq$ if $pq>4\pi Q$. In particular, for any fixed bound on $r$ the displayed size condition eventually holds. For $N=p^a q^b$, $a,b\ge1$, impose the [digit test](anchor-digits.md#3-a-test-independent-of-the-exponent) at each repeated prime. Then the same conclusion holds at $N$ and $2N$ when $N>4\pi Q$. It suffices that doubling have odd order on opposite pairs at each repeated prime, by [the doubling argument](smaller-anchor.md#3-lifting) and $p\equiv-2\bmod q,\ q\equiv2\bmod p$.

The [earlier test](smaller-anchor.md) excluded **every** twin pair because the two projected steps have ratio two up to sign. Here we retain an inversion hypothesis at one prime, with a larger size threshold for growing $r$. There is no signature calculation at either prime. We do not assert that infinitely many twin pairs satisfy the hypotheses.

**Key idea.** At ratio two the first projection can vanish at the wrong reference point. That same error has a particularly simple form in the other projection. A unit signature absorbs everything except two isolated positions. They would force an impossible symmetry.

![At the other prime the two errors force invariance under a ratio of two and five.](twin-anchor.svg)

## 1. Project the discrepancy

Assume a witness is missing at $N$ or $2N$. Put $m=pq$. The [odd coefficient sign argument](anchored-powers.md#1-from-a-missing-witness-to-equal-sets) applies since $q\not\equiv\pm1\bmod p$ rules out an old prime. The folded cutoff $K$ at $m$ lies in $[0,(m-1)/2]$. Write $d=3$ or 6 for the reference denominator there and $R=\lfloor m/d\rfloor$.

At $t$ take $h=(t-1)/2$, $s=\lfloor t/d\rfloor$, $I=\min(K\bmod t,t-1-(K\bmod t))$, $J=\lfloor K/u\rfloor$. On opposite pairs set $f_j(x)=[|x|_t\le j]$ where $|x|_t$ denotes least absolute residue magnitude. The [projection formula](smaller-anchor.md#2-obtaining-the-short-gap) gives
$$
        Y_t(x)=(f_I+f_s)(x)+(f_J+f_s)(x/2).                     \tag{2}
$$
Indeed the second step is $u\equiv\pm2\bmod t$. The sign vector has zero binary autocorrelation and pairs to zero with every unit signature in the real cyclotomic field of conductor $t$. The same facts hold at $u$ with no inversion hypothesis there.

As in the cited projection formula, inversion after quotienting by $r$ and pairing along the involution if $v>0$ give
$$
                  \sum_{b\in H}Y_t(x/b)=0,\qquad |H|=l ,
$$
where $H$ is the subgroup on opposite pairs. We show that $Y_t=0$.

## 2. Keep both denominators on one line

This step adapts [the Laurent lift](anchor-rotations.md#1-the-relation-we-need). For $l=1$ the assertion is immediate. Otherwise include zero in the prefixes so $Y_t(0)=0$. In characteristic two take the additive transform against $X^{6x}$ for every nonidentity $t$th root of unity. With $P_j=X^j+X^{-j}$, $a=1$ at thirds and $a=2$ at sixths, the fraction for step $b$ is
$$
 \frac{P_{C_b}+P_{ab}}{P_{3b}}+
 \frac{P_{D_b}+P_{2ab}}{P_{6b}}=
 \frac{(P_{C_b}+P_{ab})P_{3b}+P_{D_b}+P_{2ab}}{P_{6b}},
 \quad C_b=3(2I+1)b,\quad D_b=6(2J+1)b .
$$
The sum is zero. Clear denominators. At 1 it is zero too, so the exponents pair modulo $t$ by separability.

Allow independent formal coordinates $b,C_b,D_b$ for each of the $l$ steps and quotient their rational span by all the paired differences. As in the Laurent lift, each exponent vector has length at most $6\sqrt l$, since the contribution at the numerator step has length at most six. All minors of the difference rows are bounded in magnitude by $B=(12\sqrt l)^{3l}$. By a pivot minor and Cramer's rule, any integral vector killed in the quotient evaluates to zero modulo $t$. In particular none of the denominator vectors $b$ vanish. The image of the integral lattice is free abelian and in its Laurent ring the fractions sum to zero.

No two denominator vectors are collinear. Otherwise take independent difference rows and append the corresponding two coordinate vectors. The rank increases by just one. A dependence by maximal minors as in [the threefold argument](anchor-rotations.md#4-even-one-nonidentity-symmetry-for-sufficiently-large-q) would express their ratio modulo $t$ as $A/D$ with $0<|A|,|D|\le B$. This gives $t\mid A^{2l}-D^{2l}$, a nonzero integer since the ratios are distinct up to sign. Its magnitude is less than $t$ by (1).

Thus every fraction is Laurent polynomial, since the denominator factors along one primitive lattice direction never divide a denominator along another direction. Its numerator must lie on that line too, in the following precise sense. For any nonzero coset modulo the primitive line, the two monomials at $C_b\pm3b$ would have to cancel modulo $12b$ along the line, since $P_{6b}$ is a monomial times $1+X^{12b}$. If $C_b$ lies off the line, those two terms are distinct modulo $12b$ and the terms at $-C_b\pm3b$ lie in the opposite coset. At most one of $\pm D_b$ can lie in this coset, insufficient to cancel both. Hence $C_b$ is on the line, and the same argument with a singleton forces $D_b$ there too.

Each fraction therefore depends on just its own line. Nonconstant monomials cannot cancel across lines. So each fraction is constant. Evaluating at nonidentity $t$th roots, the additive transform of $Y_t$ is constant, whence $Y_t$ is constant off zero by Fourier inversion. The constant one is impossible because the sine signature at an odd primitive root has odd total weight by Gauss's lemma and is orthogonal to $Y_t$. Thus $Y_t=0$ as claimed.

## 3. The wrong anchor and the two errors

Equation (2) with $Y_t=0$ identifies the interval between $I$ and $s$ with the doubled interval between $J$ and $s$, folding by sign. Either $|J-s|\le1$, or
$$
                 d=3,\qquad I=h,\qquad J=\lfloor t/6\rfloor .
$$
Indeed on either side of $t/4$, doubling advances by two in magnitude, so two or more terms cannot give consecutive positions unless the list straddles $t/4$. In that case the doubled list contains $h$ and forces $I=h$. At sixths this would give $J=h$ by equal lengths, impossible since doubling $h$ gives the pair of 1. At thirds, $J<s$ and $s-J=h-s$, giving the stated value.

Write $p=6z-1,q=6z+1$. In the exceptional case the solution for $K$ is unique. Use $uJ\le K<u(J+1)$ and $K\equiv h\bmod t$. In the first row $K-uJ=z+1$, in the second $K-uJ=5z$, so no second lift by $t$ fits.

| Tested $t$ | $K$ | $I'$ at $u$ | $J'$ at $u$ |
|---|---:|---:|---:|
| $p$ | $6z^2-4z$ | $z+1$ | $z-1$ |
| $q$ | $6z^2+4z$ | $z-2$ | $z$ |

At $u$ put $w=\lfloor u/6\rfloor$ and $s'=\lfloor u/3\rfloor$. In both rows $I',J'$ differ from $w$ by one in opposite directions. Replacing both by $w$ in (2) gives exactly $1+f_w$. Indeed $f_w(x)=1+f_{s'}(x)+f_{s'}(2x)$ by splitting the outer sixth into the outer third and its preimage by doubling. Restoring the displaced endpoints gives
$$
                     Y_u=1+f_w+\delta_{5/6}+\delta_{2/6}.
$$
Here subscripts of point indicators are taken modulo $u$ up to sign. For example in the first row the toggled points are $z+1$ and $2z$, with $6z\equiv-1\bmod u$.

The word $1+f_w$ is the signature of the real unit $\zeta_u+\zeta_u^{-1}-1$, by [the reference identity](rational-centers.md#1-two-orthogonality-statements). Subtract orthogonality to every translate of this unit from zero autocorrelation of $Y_u$. This gives
$$
                           Y_u(5x)=Y_u(2x)
$$
for every nonzero $x$. But take $u/24<x<u/18$. Then $2x$ is inside the sixth and $5x$ is outside. At most eight residues $x$ can send either argument to either of the two exceptional pairs. For sufficiently large $u$ this contradicts the identity.

## 4. Finish

Thus $|J-s|\le1$, giving $|K-R|<2u$. The [short gap result](smaller-anchor.md#1-why-a-short-gap-at-the-radical-suffices) now forces equality, since $2u<m^{2/3}$ for large twins. The [digit argument](anchor-digits.md#2-one-lift) under its stated test and the [angle estimate](anchored-powers.md#4-the-two-reflections-agree) finish the proof.

The [audit](audit_twin_anchor.py) checks the elementary classification, projections of the wrong anchor and failure of its two-point symmetry. It does not verify the Laurent lift or reciprocity. There is no unconditional removal of inversion or full Lean verification here. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.

[Lean](TwinErrors.lean) verifies the symmetry implication given the two orthogonality hypotheses and the two error positions, and the inequalities separating the arguments.
