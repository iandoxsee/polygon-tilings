# A uniform Lucas theorem and a finite set of possible exceptions

[Lean statements](GranvilleProof.lean) · [Verification log](granville-checks.txt) · [Original draft](varying-field-abc.md) · [Adversarial audit](audit-varying-field.md) · [Reproduction](#reproduction)

Let $P,Q$ be coprime nonzero integers. Write $a+b=P$, $ab=Q$ in $\mathbb C$, with $a/b$ not a root of unity. Let $U_0=0$, $U_1=1$ and $U_{j+2}=PU_{j+1}-QU_j$.

**Uniform consecutive tail.** There exists a single $N$ such that for every such pair and every $n\ge N$, there is an odd prime $\ell$ with
$$
 \ell\nmid Q(P^2-4Q),\qquad
 \ell\nmid U_j\ (0<j<n),\qquad
 \ell\mid U_n,\qquad \ell^2\nmid U_n.
$$

**Finiteness.** Over all these coefficients together, only finitely many triples $(P,Q,n)$ with $n>30$ can fail the displayed condition. This is stronger than finiteness of failures of odd multiplicity. The two conclusions allow the possibility of exceptional indices above 30. The constants are existential, so this gives no search range in numbers.

**What this means for 30.** [GranvilleConsequences.lean](GranvilleConsequences.lean) proves that all but finitely many coefficient pairs satisfy the displayed condition at **every** index from 31 onward. It also proves that the least universal starting index for odd multiplicity exists and is at least 31. The example $P=1,Q=2$ fails at 30 and is admissible because every positive term is odd. The remaining question is whether the least starting index is exactly 31.

[LucasEndpoint.lean](LucasEndpoint.lean) spells out the conclusion as `NewPrime` using the original recurrence in [LayerPrimitive.lean](LayerPrimitive.lean). Its lemma `of_roots` converts the complex-root assumptions to the recurrence hypotheses. In [GranvilleProof.lean](GranvilleProof.lean), `eventual_roots` places the threshold before all coefficients and roots, `eventual_odd` returns the repository's odd-exponent predicate and `finite_exceptions` proves finiteness as a Lean set of triples. These address the eventual question in [Granville §7](https://arxiv.org/abs/1212.6306). The stronger asymptotic for the product of **all** simple primitive primes in the original draft remains a paper argument.

## Exactly what Section 7 asks

[Granville, pp. 2, 4 and 18](https://arxiv.org/pdf/1212.6306) writes $b=P,c=-Q$. Section 7 asks for a threshold allowed to depend on the non-periodic sequence. The discussion of the primitive divisor theorem on p. 4 explicitly excludes $\Delta=0$. This qualification matters for the sentence in §7.

If non-periodic is read literally, $P=2,Q=1$ gives $U_n=n$. This sequence has no positive period. Every prime divides $\Delta=0$, so none can be primitive by the definition on p. 2. [GranvilleScope.lean](GranvilleScope.lean) proves this counterexample and shows that the coprime pairs with $\Delta=0$ are precisely $(\pm2,1)$.

With $\Delta\ne0$, non-periodicity suffices. Consecutive terms are coprime, so $U_j=0$ at a positive index would force $U_{j+1}=\pm1$. The addition law would give $U_{j+i}=U_{j+1}U_i$ and period $2j$. Thus the recurrence hypotheses follow. The theorem `section_seven` proves that beyond a common threshold, for every non-periodic sequence with the stated coprime nonzero coefficients, **each** of the two witness properties is equivalent to $\Delta\ne0$. Here periodicity means a positive period starting at zero.

## Why one root is enough

[Granville.lean](Granville.lean) specializes [OpenAI family 383](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/383.md) to $(x,1-x,-1)$. At arity parameter 2 the exceptional polynomial is identically 1. For any $\varepsilon,u>0$, any relative degree bound $b_0\ge1$, and any extension $E/F$ of degree at most $b_0$, the resulting bound is
$$
 h(x)\le(1+\varepsilon)(R_E(x)+T(E/F))+
 C [F:\mathbb Q]^u(1+\delta_F).
$$
Here $C$ is chosen before either field, $\delta_F$ is the log root discriminant, $T$ the relative ramification charge, and the radical counts places where $x$ or $1-x$ is not a unit. All logarithmic heights and sums are normalized by absolute degree. When $F=E$ the charge vanishes. Both uses of this inequality matter.

[SmallField.lean](SmallField.lean) constructs $E=\mathbb Q(a,\zeta)$ for a primitive $m$th root $\zeta$ and proves that $\zeta^j,a\zeta^j$ for $0\le j<m$ span it. This works when the fields intersect. [RootHeight.lean](RootHeight.lean) proves that at **every** infinite place the maximum of the two root moduli is the same, equal to $\exp(h)$ for $h=h(g)$ and $g=a/b$. Coprimality forces finite maxima to equal one. A sixth-power identity handles the lower bound when $|Q|=1$. Thus $h\ge(\log 2)/2>1/3$. Selecting a rational basis from the integral spanning set, [FieldDiscriminant.lean](FieldDiscriminant.lean) bounds the embedding determinant by $f!\exp(fh)$ and compares its square to the field discriminant. Hence $f=[E:\mathbb Q]\le2m$ and $\delta_E\le2\log(2m)+2h$.

Write $n=mk$ and use just $x=g^k/\zeta$, of height $kh$. At places away from $2nQ(P^2-4Q)$ a contact means $1-x$ has positive valuation. Each has weight $\log N\mathfrak p/f$. A simple contact gives a rational prime of exponent exactly one provided the reduced order of $g$ is $n$. [LucasContact.lean](LucasContact.lean) and [LocalInput.lean](LocalInput.lean) prove this directly using the recurrence and a divided difference. If $\ell^2$ divided the term then the square of the local prime would divide it too, so no unramifiedness hypothesis is needed. [PlaceContact.lean](PlaceContact.lean) realizes this calculation in the valuation ring, using $1-x$ itself as a generator at a simple contact.

If the reduced order is smaller, the [order lemma](CyclotomicOrderSieve.lean) forces a prime $p\mid k$ with $p\nmid m$ for which $g^{k/p}$ reduces to the **single prescribed root** $\zeta^s$, $ps\equiv1\bmod m$. [ContactSieve.lean](ContactSieve.lean) checks the exponent even for $m=1$. There is no coprimality requirement on $m,k$.

Let $L$ list the primes $p\mid k$, $p\nmid m$. Count every repeated contact twice and cover every simple old contact by its prescribed factor. For a failure, [RealContact.lean](RealContact.lean) gives
$$
 2R_{\rm good}\le kh+\log2+
 \sum_{p\in L} ((k/p)h+\log2).
$$
This uses the bound on the sum of positive local valuations by the height, proved there for any finite set of places. [Construction.lean](Construction.lean) bounds the discarded radical by $\log(8n)+4h$. The proof uses actual real weights. The separate [integer certificate](contact-budget.md) is a useful check of the elementary counting step.

## The first use gives a common tail

[IndexSplit.lean](IndexSplit.lean) puts the smallest distinct prime factors into $m$, leaving the largest $\lceil r/3\rceil$ outside when $r$ distinct primes occur. It proves
$$
 m\le 4k^2,\quad n\le4k^3,\quad
 2\sum_{p\in L}k/p\le k,\quad 2^{|L|}\le k.
$$
Use $F=E$, $\varepsilon=u=1/8$, $b_0=1$. The height inequality requires radical roughly $8kh/9$. Under failure the good radical is at most roughly $3kh/4$. The difference grows linearly in $k$ and all overhead is $O((C+1)\sqrt{k}\,h)$. [FieldBounds.lean](FieldBounds.lean) and [RealContact.lean](RealContact.lean) verify the estimates and the contradiction, with the factor two in the determinant estimate absorbed into $C$. The sufficient strict bound is $n>4[360(\lceil2C\rceil+1)]^6$. [LucasReduction.lean](LucasReduction.lean) constructs the fields and discharges the hypotheses. No effective value of $C$ is used.


## The second use bounds all failing coefficients

Fix an integer $N\ge1$ large enough to include all possible failing indices. In the Lean proof this is one more than the threshold just obtained. For $30<n\le N$ use a different split. In [BoxSplit.lean](BoxSplit.lean) put into $m$ one copy of each distinct prime except the two largest, leaving $k=n/m$. If there are just two primes and the smaller is 2, put 2 in $m$ as well. For prime powers use $m=1$. With the same definition of $L$ as above,
$$
 |L|\le 2,\qquad k-\sum_{p\in L} k/p\ge 11.
$$
For example $n=42$ gives $m=2$, $k=21$ and $21-7-3=11$. At $n=36$ the overlap between $m=2$ and $k=18$ is harmless. Only 3 occurs in $L$, giving $18-6=12$.

Now take $F=\mathbb Q$, $b_0=2N$, $\varepsilon=1/(4N)$ and $u=1$. The base field cost is 1. Call the new constant $D\ge0$. [ChargeBound.lean](ChargeBound.lean) compares the actual charge over $\mathbb Q$ with the normalized discriminant using the upstream ramification bound, valid also at wildly ramified places.

There is a useful saving for the discriminant of the recurrence. Places over $2nQ$ cost at most $\log(2n)+2h$. At any remaining place over $P^2-4Q$, the roots coincide after reduction, so $g$ reduces to one. We charge all these places to $h(1-g)\le h+\log2$. This saves a full $h$ compared with using the size of the integer discriminant. With this saving, [Discard.lean](Discard.lean) proves under failure
$$
 2R_E(x)\le (2k-5)h+2\log(2n)+5\log2.
$$
Adding twice the charge gives
$$
 2(R_E(x)+T(E/\mathbb Q))\le (2k-1)h+12N+5.
$$
Since $2k\varepsilon\le1/2$, the height inequality forces
$$
 h\le H=4(12N+5)+4D,\qquad |P|\le2e^H,\qquad |Q|\le e^{2H}.
$$
[FiniteFailures.lean](FiniteFailures.lean) places all failures in the product of three finite integer intervals. This argument bypasses Faltings. The [alternative calculation](finite-bridge.md) uses a different choice of constants and a cyclotomic polynomial estimate to improve the symbolic bound. Neither version supplies numerical values of the constants.

## What the audit found

The [independent derivation](audit-varying-field.md) found no counterexample to the proposed implication. A tempting shortcut would have been wrong. For $P=1,Q=7,n=6,m=3$ the first prime 5 contributes at only one of the two primitive roots. Equal allocation of each rational prime over the roots cannot be assumed. The existence proof above works with a single root and uses only descent of a simple contact. The product asymptotic needs the separate summation argument.

The [local tests](audit-results.txt) cover 326,310 recurrence comparisons and include inert primes, nonreal roots, repeated factors and overlapping splits. [SquareClass.lean](SquareClass.lean) also proves the square class obstruction for a failure of **odd multiplicity**, given the layer product identity. This offers a separate route for investigating specific indices. Failure of multiplicity one alone would allow exponent three and does not imply that obstruction.

## Verification results

The following run describes [the original linked proof at 24f87ee](https://github.com/iandoxsee/polygon-tilings/tree/24f87eee07c65b5e3a046b3db5576596a8141125/working-notes/lucas-frontier/quarter-signs). A [subsequent run](one-constant.txt) builds these results and the new [single-constant bound](one-constant.md) in the same project, including four additional modules.

The [run log](granville-checks.txt) records the build and axiom reports. The 884 OpenAI modules were rebuilt from source against pinned dependencies. The full script then compiled 25 local modules in a new directory, including the linked theorem and the two cutoff corollaries. Lean's module checker replayed the upstream theorem module, the linked results and the corollaries from their imports.

A separate replay into an empty environment checked 109,508 declarations for the upstream theorem, growing to 111,082 with the Lucas endpoints, the exact Section 7 statement and its boundary cases. The two later corollaries in [GranvilleConsequences.lean](GranvilleConsequences.lean) have the module check and axiom reports only. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. All replays used Lean 4.34.1's kernel. The upstream Comparator program was not run.

## Reproduction

Use a checkout of [openai/math at a2bbc6fd](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185), Git, Python 3.10 or later and Lean 4.34.1 with Lake. Start in this directory. The following uses a sparse checkout and a dedicated build directory. The build downloads Mathlib caches and compiles the OpenAI sources locally.

~~~sh
src=$PWD
base=$(mktemp -d)
pin=a2bbc6fd79ca59f967fa6599169d1e688ca75185
git init -q "$base/math"
git -C "$base/math" remote add origin https://github.com/openai/math.git
git -C "$base/math" fetch --depth 1 --filter=blob:none origin "$pin"
git -C "$base/math" sparse-checkout set --no-cone --stdin <<'LIST'
/lean/OAI/NumberTheory/Vojta/
/lean/OAI/NumberTheory/ABC/
/lean/OAI/NumberTheory/Transcendence/
/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/
/lean/OAI/LinearAlgebra/GeneralLinear/
/lean/OAI/LinearAlgebra/Determinant/Jacobi.lean
/lean/OAI/LinearAlgebra/Unitriangular/Basic.lean
/lean/OAI/MeasureTheory/WeakLimit/
/lean/OAI/MeasureTheory/WeakLimit.lean
/lean/OAI/RingTheory/AdditivePolynomial.lean
/lean/ComparatorChallenges/SharpHigherABC.*
/lean/lake*
/lean/lean-toolchain
LIST
git -C "$base/math" checkout --detach "$pin"
sh verify_granville.sh "$base/math" "$base/build" full
~~~

The script also accepts **reduce** to stop with the source proposition as a hypothesis. Use `CACHED=1` only if all required Mathlib products are already present. The [input audit](audit_imports.py) compares 889 files against the pinned Git tree, including the 884 OpenAI modules in the import graph. The source scan is a precaution. The substantive checks use the kernel. The [Lake project](granville-lake.toml) keeps the dependencies needed here and checks the resolved package revisions against the upstream manifest.

[ChallengeMatch.lean](ChallengeMatch.lean) is generated from the [challenge statement](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/SharpHigherABC.lean) in a fresh namespace, with its goal expressed as a proposition. The script checks the regenerated file byte for byte. The lemma `agrees` checks definitional equality. The final file also assigns the actual proof directly to that extracted proposition and requests nine axiom reports. This is a targeted statement comparison, separate from the upstream Comparator program.

For additional checks, continue in the same shell. In a reused directory set `work` to the path printed by the script for this run.

~~~sh
cd "$base/build"
work=$(ls -dt "$PWD"/lucas.* | head -1)
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
leanchecker -v OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc GranvilleProof
leanchecker -v GranvilleConsequences
lean --root="$src" -c Replay.c "$src/Replay.lean"
leanc -O2 -o replay Replay.c
./replay GranvilleProof OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc \
  Granville.eventual_simple Granville.eventual_odd Granville.eventual_roots \
  Granville.finite_exceptions \
  Granville.section_seven Granville.repeated_pair Granville.literal_counterexample
~~~

[Replay.lean](Replay.lean) collects the transitive kernel dependencies of the named declarations, rejects partial or unsafe dependencies and unexpected axioms, and replays the closure into an empty environment. This uses Lean's own kernel, so a kernel bug could affect both checks. The source build uses the standard cached Mathlib dependencies. The additional replay checks the Mathlib declarations needed for the proof as well.

The smaller elementary checks use Lean 4.24.0. Run `sh verify_contacts.sh` and `sh verify_square_class.sh` from the source directory. See [contact checks](contact-checks.txt) and [local audit](audit-results.txt).
