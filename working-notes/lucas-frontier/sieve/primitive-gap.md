# What survives after removing every proper period?

**Proof draft for review.** A binary pattern on a cycle can have full period while being a sum of shorter-period patterns. For example on 15 positions, adding patterns of periods three and five can do this. The earlier [period test](moving-gap.md) could leave such a sum untouched. We now rule it out for sufficiently late failures under the conditions below.

![On a 15-cycle two differences leave only the characters of order 15](primitive-gap.svg)

Fix coprime nonzero integer Lucas coefficients $P,Q$ with nonreal roots of nontorsion ratio. Use $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$. Let $\operatorname{rad}(n)=pq$ or $2pq$ with distinct odd primes $p,q$, and $q$ tending to infinity. Allow $n/\operatorname{rad}(n)\le q^\kappa$ for the small fixed $\kappa$ of [moving gap, §6](moving-gap.md#6-varying-the-coefficient-class-pivot-and-sampling-exponent). Failure means no prime outside $P^2-4Q$ first divides $U$ at index $n$ with odd valuation.

Let $G=\mathbb F_q^\times/\{\pm1\}$ have order $d=(q-1)/2$. Require $p\not\equiv\pm1\bmod q$ and write $o$ for its order in $G$. Take a positive odd primitive root $g$ modulo $q$. Let $R_g(X)$ have as its coefficient of $X^i$ the negative-sign bit of the sine unit $Z^{(1-g)/2}(1-Z^g)/(1-Z)$ at $Z=\exp(2\pi i g^i/q)$, for $0\le i<d$. Write
$$
 D=\gcd(R_g,X^d-1),\qquad d=2^a m,\quad m\text{ odd}.
$$
All polynomials are binary. At a failure the cited proof gives a word
$$
 Y'=C+A(x)+B(px),\quad A=f_{j_1}+f_s,\quad B=f_{j_p}+f_{s'}
$$
orthogonal to the primitive-root row and its translates, with zero self-correlation. Here $f_j$ indicates the first $j$ folded positions and $j_e=\lfloor q\|e\beta\|\rfloor$ for the sampled angle $\beta$ of that proof. The reference prefixes may differ or be empty. We let $X=T_g$ act by $F(x)\mapsto F(gx)$. Thus orthogonality reads $R_g(T_g)Y'=0$, giving the indicated orientation of $D$. This uses only the projected word and its two correlation properties.

**Necessary condition.** For any bounded number of distinct primes $r\mid d$, form the product
$$
 L=\prod_r (1+X^{d/r}).
$$
Skip the prime 2 if $o=2$. A sufficiently late failure requires
$$
 \deg D-\deg\gcd(D,L)\gg\sqrt q.
$$
The constant may depend on the number of primes selected. This works with no lower bound on the sizes of the subgroups removed, even for simultaneous orders 2 and 3, where canceling denominators require care. Compare [rank cover, §5](rank-cover.md).

If $\omega(d)$ is bounded and $o\ne2$, select *every* prime. All proper periods together are removed, even when their least common multiple equals $d$. Only primitive $m$-th roots count, and a root counts only to the extent that its multiplicity in $D$ exceeds $2^{a-1}$ if $a$ is positive, or zero if a vanishes. Among these roots one may count at most one side of each inverse pair of Frobenius orbits, and no self-inverse orbit. Equivalently sum the larger of the two total excesses in each distinct pair. A failure requires this sum to be $\gg\sqrt q$. The assertion of **at least one surviving orbit** still holds if $2^{\omega(d)}\log(2^{\omega(d)}+1)=o(\log q)$.

## A general sparse-annihilator lemma

Take any nonempty set $S$ of folded multipliers with $l=2|S|$ and $l\log(2l)=o(\log q)$. If $\sum_{h\in S}Y'(hx)$ is constant then **$pS=S$**. This does not assume $S$ is a subgroup. Thus an annihilator not invariant under $p$ needs at least a constant times $\log q/\log\log q$ terms under the stated sampling bound. In particular if $o>|S|$ no such nonempty set exists.

Indeed assume $h_*\in S\setminus pS$. Use the [lattice lift](moving-gap.md) of moving gap §2 for the $l$ terms. Keep separate formal coordinates for each term even when steps coincide, so each pairing row still has length at most $6\sqrt l$. Equality after lifting implies equality modulo $q$. In particular each denominator carries at most one $A$ and at most one $B$. Let $a_i$ denote the denominator labels (reciprocals of the multipliers), and $c_i$ the numerator labels. In residues $c_i/a_i$ equals $U=3(2j_1+1)$ or $V=3(2j_p+1)$ according to type. All the comparisons below are in the lifted lattice unless specified. Put $M=(6\sqrt l)^{2l}$. On a common rational line ratios of two formal vectors have numerator and denominator bounded by $M$, via the same pivot minors. A vector of type $A$ cannot have its numerator on the denominator line because that would make $U$ a bounded-height rational modulo $q$, impossible by the irrationality estimate in [moving gap](moving-gap.md). We may even exclude height $(10M)^{10}=q^{o(1)}$ by that estimate with $\theta$ the argument of the original root ratio in turns. For bounded $l$ and bounded sampling stride, irrationality alone suffices. For growing stride or growing $l$ apply the logarithm estimate in §6 of that proof. Multiplying an approximation of height $H=q^{o(1)}$ by its denominator would give $\|6v(n/\operatorname{rad}(n))\theta\|\ll H/q$ with $1\le |v|\le H$, impossible there.

Look at the denominator line of the singleton $A(h_*x)$. On this line choose the largest denominator length having *some* numerator off the line. In the Laurent expression take the coefficient of the nonzero coset of such a numerator modulo this line. The pole at a primitive root of the odd part of three times this length has strictly higher order than any pole from a shorter denominator. Longer denominators have no monomial in this coset. Consequently a second numerator with the same denominator up to sign must belong to the same coset up to sign. Its type must be opposite. This shows
$$
                  U\pm V = b \pmod q
$$
for a rational $b$ of height at most $2M$. Indeed the lifted sum or difference of the two numerators is collinear with their common denominator, so use the same minor comparison with one column replaced by a signed sum.

Now take the nonzero coset of the original singleton numerator. No other term with denominator on this line can contribute there. If another did, its denominator would be $r$ times the singleton denominator for a rational r of height at most M with $r\ne\pm1$, and for $W=U$ or $V$ we would have
$$
                  U\pm rW=b'\pmod q
$$
with $b'$ of height at most $2M$. Substituting the previous relation forces $U$ to be rational modulo q of height at most $(10M)^{10}$, impossible. Thus the singleton has an uncanceled pole, the contradiction.

## Filtering every proper period

Represent each factor of $L$ by $1+T_{h_r}$ where $T_h F(x)=F(hx)$ and $h_r=g^{d/r}$ generates the subgroup of order r. Let $S$ consist of all products over subsets of the chosen generators. Its size is $2^k$ with $k$ primes selected, by coprime orders. Its stabilizer is trivial except possibly for the involution when two is selected, since translation on each odd prime component cannot fix a two-element set unless trivial. As we skip two when $o=2$, we have $pS\ne S$. The lemma gives nonconstancy.

## Counting the surviving roots

For $k$ selected primes the filtered word is a constant plus at most $2^{k+2}$ cyclic intervals. Its rank for bounded $k$ is therefore $\gg_k\sqrt q$ by [rank cover](rank-cover.md). Its minimal annihilator is $M_Y/\gcd(M_Y,L)$ where $M_Y\mid D$ is the original minimal annihilator. The degree of that annihilator is the rank by cyclicity. Since $M_Y\mid D$, this proves the stated degree bound.

When all prime factors are selected, the factors for odd r kill every nonprimitive $m$-th root with full multiplicity, and the factor for two, if present, removes half the multiplicity at each primitive $m$-th root. The zero autocorrelation of the word implies that the two multiplicities in $M_Y$ at a root and its inverse sum to at most $2^a$: the word polynomial times its reversal is zero modulo $X^d-1$, and the annihilator takes complementary multiplicities, up to reversal. Thus at most one excess survives in each inverse pair, and none survives in a self-inverse orbit. For growing $k$ nonconstancy alone implies positive degree.

## Checks and scope

Run `python3 -B primitive_gap_audit.py` with SymPy. The [script](primitive_gap_audit.py) checks the stabilizers and 272 filter ranks on test prefixes. [CyclicInversion.lean](CyclicInversion.lean) checks the local cyclic multiplicity argument for the self-inverse case, assuming the product divisibility ([axioms](cyclic-inversion-lean.txt)). The lattice lift, reciprocity and general rank conclusions remain paper arguments. We do not know that the required excess is always unavailable. When $o=2$ we retain the odd filters alone, without claiming removal of every proper period.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs and checks.
