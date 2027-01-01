# Adversarial review of the varying-field Lucas argument

See the [separate verification report](granville-proof.md) for the source build and the Lean proof of existence and finiteness.

**Finding.** I found no mathematical failure of the implication from the stated varying-field inequality to the uniform asymptotic. Below is a second derivation from the source theorem. It avoids identifying the ramified primes of a compositum, computing the discriminant of a cyclotomic field, or interchanging a limit with the choice of the error parameter. The result still depends on the external theorem. This audit checks its statement and conventions and does not certify its implementation.

The target is the [draft at 07cc08c8](https://github.com/iandoxsee/polygon-tilings/blob/07cc08c8fc244e72e2f3df9fa67816e5b7a6c441/working-notes/lucas-frontier/quarter-signs/varying-field-abc.md). Write $P,Q$ for coprime nonzero integers, $\alpha,\beta$ for the roots of $X^2-PX+Q$, and $\Delta=P^2-4Q$. Assume $g=\alpha/\beta$ is nontorsion. Set $H=\log\max(|\alpha|,|\beta|)$. Let $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. The product $S_n$ runs over primes away from $\Delta$ that first divide the sequence at positive index $n$ and divide $U_n$ exactly once.

## 1. What the external statement actually buys

I checked the following sources at the pinned revisions.

* [OpenAI theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean) and [ratio field](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/HigherAbc/HeightInequality.lean). The arity parameter is 2 for three coordinates. Take the same field for both fields, relative degree bound 1, cost exponent 1. The ratio field over itself has degree 1. The exceptional polynomial is forced to be 1. For fixed positive $\varepsilon$ the real constant is chosen before either field or the tuple. It may be enlarged to its nonnegative part.
* [Height and radical](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/ProjectiveRadical.lean), [field terms](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/FieldTerms.lean), [discriminant](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Statements.lean). Both tuple height and radical divide by the absolute degree $f$. The radical counts a prime ideal once if the three valuations are unequal. The relative ramification charge vanishes for an identity extension. The cost is exactly $f+\log|D_F|$.
* [Mathlib number-field height](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/Height/NumberField.lean). The formulas named `mulHeight_eq`, `totalWeight_eq_finrank` and `absNorm_mul_finprod_finitePlace_eq_one` have archimedean multiplicities summing to $f$. For integral tuples generating the unit ideal, the finite product is 1. There is no second division by $f$.

In particular the draft's affine triple $(x,1-x,-1)$ gives its input (A). Retaining the first and third coordinates only decreases each local maximum, and $-1$ has valuation zero everywhere. The stronger-looking uniformity follows directly from the quantifier order. An ordinary constant depending arbitrarily on $F$ would break this argument.

## 2. A proof using integral tuples and discriminant bounds by determinants

Use any split $n=km$ with $m,k\ge1$. Fix $\zeta_0$ of exact order $m$ and $F=\mathbb Q(\alpha,\zeta_0)$. For each primitive $m$th root $\zeta$ define
$$
    A(j,\zeta)=\alpha^j-\zeta\beta^j,\qquad
    a=(\alpha^k,-A(k,\zeta),-\zeta\beta^k).
$$
The sum is zero. All coordinates are nonzero since $g$ is nontorsion and $Q\ne0$. The entries are integral and no prime ideal contains both outer entries, as it would contain both $P$ and $Q$. Hence the height of $a$ is at least $kH$ by considering its outer entries at each embedding. This works even when the roots are complex conjugates and $|g|=1$. The radical is supported on primes over $Q$ and primes dividing $A(k,\zeta)$.

The integral elements $\zeta_0^i,\alpha\zeta_0^i$ for $0\le i<m$ span $F$ over $\mathbb Q$. Indeed the span is a finite dimensional subalgebra of a field, hence a field. Choose a basis from that set. Then $f\le2m$, and all entries of its embeddings matrix have modulus at most $e^H$. Here $H\ge(\log 2)/2$ by $|Q|\ge2$, or, for $|Q|=1$, by the quadratic formula after excluding torsion. The absolute discriminant of this basis is the square of the determinant modulus and is at least $|D_F|$ by the integral lattice index formula. Consequently
$$
 \log|D_F|\le 2\log(f!)+2fH\le 2f(\log f+H).
$$
No disjointness hypothesis or ramification calculation is required.

For a prime ideal $\mathfrak p$ above $\ell$ put $w_{\mathfrak p}=\log N\mathfrak p/f$ and use the integer valuation. Write $e_{\mathfrak p}$ and $f_{\mathfrak p}$ for ramification index and residue degree. The identity $\sum_{\mathfrak p\mid\ell}e_{\mathfrak p}f_{\mathfrak p}=f$ gives
$$
 \sum_{\mathfrak p\mid\ell}w_{\mathfrak p}\le\log\ell,\qquad
 \sum_{\mathfrak p\mid\ell}e_{\mathfrak p}w_{\mathfrak p}=\log\ell.
$$
Remove primes above $2nQ\Delta$ at a cost $B=\log|2nQ\Delta|\le\log(8n)+4H$ in the radical. Let $R$ count the remaining primes dividing $A(k,\zeta)$ with weights $w_{\mathfrak p}$, and $M$ count them with multiplicities. The external theorem and the ordinary norm identity give
$$
 R\ge\frac{kH-C_\varepsilon(f+\log|D_F|)}{1+\varepsilon}-B,\quad
 M\le \frac{\log|N_{F/\mathbb Q} A(k,\zeta)|}{f}\le kH+\log2.
$$
The norm inequality holds for every positive exponent $j$ in place of $k$ by bounding each archimedean factor by $2e^{jH}$. There is no need to control cancellation between nearly equal roots. The mass of valuation-one contacts is at least $2R-M$ by the inequality $[v=1]\ge 2-v$ at each $v\ge1$.

## 3. Can the contacts all be old?

At a remaining contact the reduction of $g^k$ equals that of $\zeta$, of order $m$ because $X^m-1$ has distinct roots in residue characteristic prime to $m$. If $d$ is the reduced order of $g$, then $d\mid n$. For **each** prime $p\mid n/d$, the relation $d\mid n/p$ rules out $p\mid m$ by the exact order of $g^k$. Thus $p\mid k$ and $p\nmid m$, even when $k$ and $m$ share prime factors. The residue of $g^{k/p}$ is an $m$th root whose $p$th power is $\zeta$. For $ap\equiv1\pmod m$ it must equal the residue of $\zeta^a$. At $m=1$ use 1.

Therefore the entire old mass without multiplicity is bounded by the sum of normalized log norms of $A(k/p,\zeta^a)$ over $\mathcal L=\{p\mid k:p\nmid m\}$, with $p$ prime. This costs at most $kH\sigma+|\mathcal L|\log2$ where $\sigma=\sum_{p\in\mathcal L}1/p$. The prescribed root depends on $p$ and the chosen $\zeta$ alone. A union bound over all $m$th roots would lose too much.

Let $T_\zeta$ count the remaining simple contacts with $d=n$. Subtracting all old mass covers all old simple contacts, giving
$$
 T_\zeta \ge
 kH\left(\frac{1-\varepsilon}{1+\varepsilon}-\sigma\right)
 -\frac{2C_\varepsilon(f+\log|D_F|)}{1+\varepsilon}
 -2B-(1+|\mathcal L|)\log2.
$$

## 4. Descend by inequalities to avoid a splitting assumption

At a good prime, $\beta$ and $\alpha-\beta$ are units. The identity $(\alpha-\beta)U_j=\beta^j(g^j-1)$ identifies the first positive index with $d$. At $d=n$, there is exactly one primitive $\zeta$ reducing to $g^k$, because all $m$th roots are in $F$ and remain distinct. Factoring $\alpha^n-\beta^n$ at all those roots yields
$$
 v_{\mathfrak p}(A(k,\zeta))=e_{\mathfrak p}v_\ell(U_n).
$$
A single simple contact therefore forces a rational witness of multiplicity one, with no ramification assumption. Summing gives the sandwich
$$
 \sum_{\zeta\text{ primitive}}T_\zeta
 \ \le\ \log S_n
 \ \le\ B+\sum_{\zeta\text{ primitive}}\frac{\log |N_{F/\mathbb Q} A(k,\zeta)|}{f}
 \ \le\ B+\varphi(m)(kH+\log2).
$$
On the left, each place has only one matching root, and all places over a rational prime together have weight at most $\log\ell$. On the right, allow all bad rational primes at cost $B$. Every remaining prime counted in $S_n$ contributes $\sum e_{\mathfrak p}w_{\mathfrak p}=\log\ell$ to the norm sum. These bounds suffice even if the contributions to individual roots are unequal. The sharper equality in the original draft also holds by its separate unramifiedness and first-order arguments.

## 5. Check the uniform limit

Take $y=(\log n)/20$, $m=\prod_{p\mid n,\ p\le y}p$ and $k=n/m$. The draft's elementary dyadic binomial bound $\sum_{p\le y}\log p\le4y\log2$ implies $m\le n^{1/4}$, with room to spare. All omitted primes exceed $y$ and divide $n$, so $|\mathcal L|\le\log n/\log y$ and $\sigma\le20/\log y$ when $y>1$. Also
$$
 1-\sigma\le\frac{\varphi(n)}{k\varphi(m)}
 =\prod_{p\in\mathcal L}(1-1/p)\le1.
$$
Since $H\ge(\log2)/2$, the ratio of the field cost to $kH$ is $O((1+\log n)/\sqrt n)$ and the ratio of $B+(1+|\mathcal L|)\log2$ to $kH$ is $O((1+\log n)/n^{3/4})$. These constants are independent of $P,Q$, including pairs that vary with $n$. Summation and division by $\varphi(n)H$ now give a uniform upper limit at most 1 and lower limit at least $(1-\varepsilon)/(1+\varepsilon)$ for each fixed $\varepsilon>0$. Only then take $\varepsilon$ arbitrarily small. For eventual positivity one fixed $\varepsilon<1$ and one primitive root suffice.

## 6. What survives at a fixed index

For $d>2$ the integral homogeneous cyclotomic factor is
$$
 L_d=\prod_{\{\xi,\xi^{-1}\}\text{ primitive }d}
      (P^2-(2+\xi+\xi^{-1})Q).
$$
Each factor in parentheses is the product of $\alpha-\xi\beta$ and $\alpha-\xi^{-1}\beta$. Galois invariance and integrality give $L_d\in\mathbb Z$. With $L_1=1,L_2=P$, the product of $L_d$ over $d\mid j$ equals $U_j$. Given this identity in absolute values, [SquareClass.lean](SquareClass.lean) proves that the absence of a witness forces $L_n=a y^2$ for a signed squarefree divisor $a$ of $n$. It derives the coprimality and first-occurrence claims using the project's existing lift and discriminant lemmas. There is no need to assume a prime classification for cyclotomic values.

For $n>30$ let $s=\varphi(n)/2$ and $F_n(X)=\prod(1-(2+\xi+\xi^{-1})X)$ over the same pairs. The coefficients are integral by the same Galois argument. Equal traces force equal inverse pairs, and a zero coefficient of $X$ in a factor would require $\xi=-1$. Thus $F_n$ is squarefree of degree $s$. The positive integers with $\varphi(n)\le10$ are $1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,18,20,22,24,30$, as follows by considering $p^{e-1}(p-1)\mid\varphi(n)$ for every $p^e\Vert n$. Hence $s\ge6$. The smooth model of $F_n(X)=a Z^2$ has genus $\lfloor(s-1)/2\rfloor\ge2$. Each failure yields a rational point $(Q/P^2,y/P^s)$, whose first coordinate recovers $Q$ and $|P|$ in lowest terms. Faltings then gives only finitely many failures for each fixed $n>30$. Combining with the uniform tail gives finitely many triples overall. This argument gives neither an explicit list nor emptiness, and concerns odd multiplicity in this fixed-index step.

## 7. What was executed

Run `sh verify_square_class.sh` using Lean 4.24.0 and Python 3.10 or later. Set `LUCAS_SRC` to the directory containing `LayerPrimitive.lean`, `LucasDiscriminant.lean` and `LucasLift.lean` when they are separate from these files. [Run log](audit-results.txt).

* Lean checks the square-class reduction, ending at `LucasSquareClass.twist_of_factorization`. The divisor-product identity is an explicit hypothesis. The specific polynomial identity, Faltings, the number-field estimates and the full asymptotic remain paper arguments here.
* [Local test](check_local.py) works in $(\mathbb Z/\ell^2)[A]/(A^2-PA+Q)$, computing $g=A^2/Q$ directly. At split primes this retains both branches and at inert primes the residue field has order $\ell^2$. Raising $g^k$ to the power $\ell^2$ lifts its reduction to a root of unity because the reduction is fixed and the principal units modulo $\ell^2$ are killed. For each contact the test multiplies the lifted factors, checks the other factors are units and compares with the independently computed recurrence. It also tests every prime lost from the order. There were 326,310 recurrence comparisons and 26,680 contacts, including 1,082 repeated contacts and 4,130 cases with overlapping $m,k$. These tests exercise local algebra only. They cannot test the external height theorem.

## 8. A further consequence of the per-root estimates

**Two distinct simple witnesses at multiples of an imaginary quadratic conductor.** This paper corollary uses the same external inequality. Suppose $K=\mathbb Q(\alpha)$ is imaginary quadratic, with conductor $c=|D_K|$, and $c\mid n$. Each sufficiently large such $n$ has two distinct primitive primes of multiplicity one. The assertion is uniform when $c\le n^{1/8}$. In particular it holds along all sufficiently large multiples of $c$ for each fixed pair with nonreal roots.

To see this, replace $m$ by the least common multiple of $c$ and the original small-prime product, resetting $k=n/m$. This $m$ divides $n$ and satisfies $m\le n^{3/8}$. The field cost divided by $kH$ is still $O((1+\log n)n^{-1/4})$. Adding prime factors to $m$ can only shrink the omitted prime set. All bounds above apply to this possibly nonsquarefree $m$.

By the quadratic cyclotomic field theorem, $K\subseteq\mathbb Q(\zeta_0)$ for a primitive $m$th root $\zeta_0$. Write $\chi$ for the quadratic character of $K$ inflated to $(\mathbb Z/m)^\times$. Then $\chi(-1)=-1$. The automorphism $\tau_a$ sending $\zeta_0$ to $\zeta_0^a$ sends $g$ to $g^{\chi(a)}$ since it either fixes or exchanges the two roots.

At any good prime of first index $n$, define $j_{\mathfrak p}$ modulo $m$ by
$$
 g^k\equiv \zeta_0^{j_{\mathfrak p}}\pmod{\mathfrak p}.
$$
The exponent is a unit modulo $m$. Applying $\tau_a$ gives $j_{\tau_a\mathfrak p}=a\chi(a)j_{\mathfrak p}$ modulo $m$. Because $\chi(-1)=-1$, we have $\chi(a\chi(a))=1$. All places above the rational prime are conjugate, so $\chi(j_{\mathfrak p})$ is a sign belonging to the rational prime. The initial choice of generator can swap the two labels.

Partition the good prime factors of $S_n$ by this sign and denote their products by $S_n^+$ and $S_n^-$. In §4 the lower and upper bounds now hold for each sign separately by summing only over the $\varphi(m)/2$ roots $\zeta_0^j$ with that sign, with no bad-prime term. Thus
$$
 \log S_n^\pm=\left(\tfrac12+o(1)\right)\varphi(n)H.
$$
In particular both classes are nonempty eventually. This extra conclusion concerns the exponent in the local root-of-unity relation. It makes no claim about equidistribution of split and inert primes.

An example shows why it matters to sum over the correct roots. Take $P=1,Q=7$, $n=6$, $m=3$, $k=2$. With $\zeta=(-1+\sqrt{-3})/2$ take $\alpha=2+3\zeta$, $\beta=-1-3\zeta$. Then $A(2,\zeta)=-8+8\zeta$ and $A(2,\zeta^2)=-10-5\zeta$, of norms $192$ and $75$ respectively. The first six terms are $1,1,-6,-13,29,120$. The simple first prime 5 contributes its entire mass to the second root and zero to the first. A per-prime equal division across primitive roots would fail in this example.
