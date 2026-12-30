# Excluding the other reference before projection

**Proof draft for independent review.** Take odd coprime integers $P,Q$ with $P^2<4Q$ and nontorsion ratio of the characteristic roots. For $U_0=0$, $U_1=1$, $U_{i+2}=PU_{i+1}-QU_i$, a witness at $n$ is a prime outside the discriminant first dividing the sequence there and occurring to odd valuation.

Let $7\le p<q$ be primes with $q\not\equiv\pm1\bmod p$. Put $N=p^a q^b$, $a,b\ge1$, and $m=pq$. Take $n=N$ or $2N$.

**First conclusion, with no inversion or signature test.** Suppose a witness is absent. Let $K$ be the folded cutoff at $m$ and $R=\lfloor m/d\rfloor$ the reference in the [odd coefficient sign argument](anchored-powers.md#1-from-a-missing-witness-to-equal-sets), with $d=3$ or $6$. Fix $0<\eta<1$. For all sufficiently large $m$ depending only on $\eta$,
$$
 K>m^{1-\eta},\qquad m/2-K>m^{1-\eta},\qquad
 |K-m/(9-d)|>m^{1-\eta}.
$$
The [short gap argument](smaller-anchor.md#1-why-a-short-gap-at-the-radical-suffices) already gives $K=R$ or $|K-R|>m^{1-\eta}$.

**Second conclusion, with quotient inversion.** Choose either index prime $t\ge m^\eta$, and call the other $u$. Write $(t-1)/2=2^v e$ with $e$ odd. Take $r\mid e$ with a power of two equal to $-1$ modulo $e/r$, permitting modulus one. Set $l=r$ if $v=0$ and $l=2r$ otherwise. Require
$$
       u^l\not\equiv\pm1\bmod t,\qquad
       t>\big(2(30\sqrt l)^{3l}\big)^{2l}.                         \tag{1}
$$
For $a=b=1$ and $m$ sufficiently large in terms of $\eta$, both $N$ and $2N$ have witnesses if $N>4\pi Q$. This extends to any exponents if the [digit test](anchor-digits.md#3-a-test-independent-of-the-exponent) holds at each repeated prime.

Previously [the separation condition](smaller-anchor.md) excluded up to $10l$ residues of $u$ modulo $t$. Here it excludes at most $2l$. The larger bound in (1) is needed only for the added cases. For fixed $l$ all size bounds eventually hold. This also gives an alternative argument for [twins](twin-anchor.md) without a twin-specific calculation. The residue $u^l=\pm1$ remains a genuine obstacle to this method.

**Idea.** Test the sign difference against a short interval around any of the three wrong cutoffs. Orthogonality survives because the difference between the two reference signs comes from a unit. One moving boundary then detects the interval. In the projection argument, steps in ratio two or five can give extra solutions, but all of them lead back to the short intervals just excluded.

![A short interval near one sixth is tested against the interval from its endpoint to one third](wrong-anchors.svg)

## 1. One moving boundary at any wrong reference

Work on unit pairs modulo $m$, using positive representatives below $m/2$. Let $f_j$ denote the prefix through $j$. Write $F=f_K+f_R$ with binary addition. By the [sign calculation](anchored-powers.md#1-from-a-missing-witness-to-equal-sets) and norm to $m$, $F$ has zero autocorrelation and, up to complementation, pairs to zero with every real unit signature. The old prime is excluded by the assumption on $q$. The number of unit pairs is even, so complementation does not change autocorrelation. In particular $F$ has even weight.

Take $c=0,1/2$ or $1/(9-d)$ and $W=f_K+f_{\lfloor cm\rfloor}$. The vector $F+W$ is a unit signature, since the outer thirds and sixths are signatures of $\zeta_m+\zeta_m^{-1}\pm1$ as in [the unit table](rational-centers.md#1-two-orthogonality-statements), and the constant one is the signature of $-1$. Consequently
$$
                    \sum_{j\in W}F(sj)
$$
is constant modulo two over all units $s$. Indeed the possible complement contributes the fixed weight parity of $F+W$, and the autocorrelation term vanishes.

If $W$ is empty, $F$ is, up to complement, the outer third, the outer sixth or the outer third evaluated at $2x$. This uses $B_6(x)=B_3(x)+B_3(2x)$ for $B_i=1+f_{\lfloor m/i\rfloor}$. Each is impossible by [the exact obstruction](third-cutoff.md#1-the-exact-obstruction). That argument needs only orthogonality to the indicated sine signatures, all of even weight, and works under translation and complementation.

Now suppose $|K-cm|\le m^{1-\eta}$ and $W$ nonempty. With $d'$ the reduced denominator of $c$, multiply positions of $W$ by $d'$ modulo sign. The numbers $x=|d'j-d'cm|$ obtained are all positive and at most $d'm^{1-\eta}$. Up to their largest member $D$ they form exactly one residue class modulo $d'$ with the filter $(x,m)=1$. Indeed all positions are on one side of $cm$ and $d'$ is coprime to $m$. For $c=0$ this is the ordinary prefix. The sum of $F(sx)$ is still constant.

Write $L=\min(K,R)$ and $U=\max(K,R)$. Let $X=U$ when $c=0$ and $X=L$ otherwise. Thus $X\asymp m$. For units $s$ with
$$
                   1.1X/D<s<1.3X/D
$$
all products $sx$ are below $m/2$. For $c\ne0$ they are also below $U$ since $U/L$ tends to at least $3/2$. Let $C(y)$ count listed positions at most $y$. The sum is therefore
$$
  \begin{cases}
        C(X/s)-C(K/s), & c=0,\\
        C(D)-C(X/s),   & c\ne0.
  \end{cases}                                                    \tag{2}
$$

If $D$ tends to infinity along a sequence of failures, apply the [reciprocal counting lemma](power-gap.md#2-counting-lemma) at scale $X/D\gg m^\eta$. Here $X/(X/D)=D$ is bounded by a fixed power of that scale. For $c=0$ include the extra term $C(K/s)$ in its proof. After inclusion-exclusion every additional numerator is at most $K=o(X)$. Thus a Fourier combination involving the leading coordinate with nonzero frequency still has numerator asymptotic to a nonzero constant times $X$. As there, bounded coordinates can be fixed away from jumps on a smaller subinterval and growing coordinates have uniform marginals. This leaves the leading coordinate uniform and independent of all the others. Both parities in (2) occur, a contradiction.

If instead $D$ stays bounded, pass to constant $D$. Compare units $s$ just below and above $X/D$ with a sufficiently small fixed relative tolerance. Only $D$ crosses the boundary, and when $c=0$ we have $K/s<1$. Both choices exist by inclusion-exclusion for the two primes. Again the sums differ, proving the first conclusion.

## 2. Keep a pair of steps together

Now use the hypotheses of the second conclusion and suppose a witness is absent. In this section the prefixes are on pairs modulo $t$. Put
$$
 h=(t-1)/2,\quad s=\lfloor t/d\rfloor,\quad
 I=\min(K\bmod t,t-1-(K\bmod t)),\quad J=\lfloor K/u\rfloor .
$$
Write $H$ for the subgroup of order $l$ on the pairs. The [quotient projection](smaller-anchor.md#2-obtaining-the-short-gap) gives
$$
      \sum_{b\in H}\left((f_I+f_s)(x/b)+(f_J+f_s)(x/(ub))\right)=0.
$$
If $uH$ is none of $2H,5H,2^{-1}H,5^{-1}H$, the separated steps argument there applies unchanged, with only $t>(72l)^{2l}$ needed. In that case $J=s$.

Otherwise, by reindexing the cosets, and possibly interchanging the two terms and rescaling $x$, we have
$$
 \sum_{b\in H}V(x/b)=0,\qquad
 V(x)=(f_A+f_s)(x)+(f_B+f_s)(x/k),                               \tag{3}
$$
where $k=2$ or $5$ and $(A,B)$ is either $(I,J)$ or $(J,I)$. We show that $V$ is constant off zero. This reordered word need not itself be orthogonal to unit signatures, so **both** constants must be allowed.

The following details extend [the twin argument](twin-anchor.md#2-keep-both-denominators-on-one-line). Set $V(0)=0$ and take the additive transform against $X^{6x}$ at every nonidentity $t$th root of unity in the algebraic closure of the binary field. With $P_z=X^z+X^{-z}$ and $a'=1$ at thirds or $2$ at sixths, put
$$
 C_b=3(2A+1)b,\qquad D_b=3k(2B+1)b,\qquad
 S_b=\sum_{j=0}^{k-1} X^{3(k-1-2j)b}.
$$
By the geometric sum, (3) says that the fractions
$$
 \frac{(P_{C_b}+P_{a'b})S_b + P_{D_b}+P_{ka'b}}{P_{3kb}}
$$
sum to zero, since $S_b P_{3b}=P_{3kb}$. Clear denominators. The result vanishes also at $1$, so all exponents pair modulo $t$ by separability.

Regard $b,C_b,D_b$ for each of the $l$ steps as independent formal vectors. Quotient their rational span by the paired exponent differences. Each cleared exponent has Euclidean length at most $15\sqrt l$, as each step contributes at most 15 in its own coordinates. Put $M=(30\sqrt l)^{3l}$. All minors of difference rows, also after appending coordinate rows, have absolute value at most $M$ by Hadamard. Thus all integral vectors killed by the quotient evaluate to zero modulo $t$, by solving in a nonzero pivot minor and using $t>M$. In particular the denominator vectors are nonzero.

Two distinct denominator vectors cannot be collinear in this quotient. Otherwise appending their two coordinate rows to independent spanning difference rows increases rank by one. The relation by maximal minors on columns witnessing this rank expresses their ratio modulo $t$ as $L/D$ with $0<|L|,|D|\le M$. Both coefficients are nonzero since each appended row raises the rank on its own. The ratio belongs to $H$ up to sign, so $t$ divides $L^{2l}-D^{2l}$. This is nonzero since the steps are distinct up to sign, and its magnitude is less than $t$ by (1).

In the Laurent ring of the image lattice the fractions still sum to zero. Each fraction is Laurent polynomial because the denominator factors along its primitive line are coprime to all other denominators. Explicitly, taking that primitive direction as one basis element, its factors have the form $z-\xi$ up to units, and substituting $z=\xi$ into a denominator off the line cannot make it identically zero.

If $C_b$ is off the line, its coset modulo the primitive line contains $k$ monomials from $X^{C_b}S_b$ distinct modulo $6kb$. The opposite coset is different, and at most one of $\pm D_b$ lies in the first coset. This contradicts divisibility by $P_{3kb}$, a monomial times $1+X^{6kb}$. Thus $C_b$ is on the line, and the same argument with one monomial forces $D_b$ there too. Each fraction is a polynomial in the corresponding line variable and its inverse, since division by a polynomial on that line cannot create a new nonzero coset. Nonconstant monomials cannot cancel across different lines. Each fraction is therefore constant. Evaluating the fraction for the identity of $H$ at all nonidentity $t$th roots gives a constant transform, proving the claim about $V$ by Fourier inversion.

## 3. Count transitions instead of classifying the intervals

Write $E_j(y)=[y\le j]+[y\le s]$ on $1\le y\le h$. We now know
$$
                      E_A(|kx|_t)=E_B(x)+\text{constant}
                 \qquad(1\le x\le h)
$$
with $|\,\cdot\,|_t$ the least absolute residue magnitude. The right side changes at most twice.

If $|A-s|\le 10$, the left side has weight at most 10 since multiplication permutes pairs. The complement of $E_B$ has weight at least $\min(s,h-s)>10$ for large $t$. Hence also $|B-s|\le 10$.

Suppose $|A-s|>10$. As real $x$ runs from $0$ to $t/2$, the distance from $kx$ to the nearest multiple of $t$ makes $k$ traversals between $0$ and $t/2$. Each traversal gives a distinct change at $s$ in the sampled left side. Indeed the integer samples on either side of the crossing are spaced by $k\le5$ in magnitude. If a sample equals $s$, pair it with its neighbor on the greater side. The other threshold is too far away to interfere. This excludes $k=5$.

For $k=2$, if $10\le A\le h-10$, the same argument at $A$ gives two more changes, impossible. Thus $A$ lies within ten of an end. The two changes at $s$ are within two of $s/2$ and $(t-s)/2$ in the $x$ coordinate. Since they must occur at the two cuts $s,B$ on the right, $d=6$ is impossible and $d=3$ forces $|B-t/6|\le 3$.

In all cases $J$ is within a bounded distance of $s,0,h$ or $t/6$ (the extra sixth arises only at thirds). Hence $K$ is within $O(u)$ of one of $m/d,0,m/2,m/6$. Since $u\le m^{1-\eta}$, use §1 and the short gap argument with exponent $\eta/2$. The only possibility is $K=R$. Now the [digit lifts](anchor-digits.md#2-one-lift) followed by the [angle bound](anchored-powers.md#4-the-two-reflections-agree) give the second conclusion.

The [finite checks](audit_wrong_anchors.py) test the endpoint alternatives including the constant-one branch, the short progression count and the grouped transform numerator. They do not verify the asymptotic estimates, number-field steps or Laurent lift. No complete formalization or novelty claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.

[WrongAnchors.lean](WrongAnchors.lean) checks the transition argument in §3 from agreement up to a constant on positive representatives. The theorem `alternatives` treats both constants and obtains $B=\lfloor t/6\rfloor$ exactly in the exceptional branch for $t\ge1001$. It does not establish the comparison itself.
