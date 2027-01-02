# Which upstream results change the Lucas argument?

[Composite density](composite-density.md) · [Projected descent](uniform-projection.md) · [Effective height](price-review.md) · [Local limitation](direct-review.md)

This is a targeted review of the public repository catalogues, source statements and relevant proofs, not verification of the complete collections.

## OpenAI

The public [math collection](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185) was still at the revision pinned for the [earlier Granville argument](granville-proof.md). The useful addition for this round was already present there.

* [Family 021](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/021.md) bounds the length of every interval needed to find an integer coprime to a prescribed modulus with $k$ prime factors. The [target](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/JacobsthalImproved.lean) specifies signed starting points. The [proof](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Jacobsthal/Conclusions/IteratedLogBound.lean) supplies the iterated logarithm improvement. Our two-window argument also avoids collisions modulo the complementary conductors, a condition beyond coprimality. The upstream result is cited on paper here. It was not rebuilt or imported into our new Lean lemmas. The global density estimates do not depend on it.
* [Family 383](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/383.md) still supplies the effective height machinery. [PriceReview.lean](PriceReview.lean) uses the existing pinned builds to prove the exact least scale for our current setup. Computability of an optimal rational abc multiplier by itself gives no small bound for the Lucas argument over varying number fields. The proposed exceptional-set algorithms would also need uniform control as the conductor changes.
* [Family 020](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/020.md) concerns densities of power-free polynomial values. It cannot by itself exclude individual square values in a family of increasing degree. [Family 029](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/CONTENTS.md) concerns primitive roots for varying primes. An estimate over a positive proportion of primes does not control a prescribed index.
* The [cycle double cover theorem](https://github.com/openai/cdc-lean) starts from a bridgeless graph. It supplies no lower bound on the edges passing the arithmetic tests. A [bounded prime gap project](https://github.com/openai/PrimeGaps186) explicitly lists conditional inputs and does not supply coprimality in each prescribed interval.

## Anthropic

The [formal-math catalogue](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) includes a theorem about simple zeros of the Riemann zeta function. It does not supply uniform estimates for the varying real signatures of cyclotomic units. The [Fermat project](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md) uses a Fermat equation at prime exponent at least five to construct its Frey curve. A Lucas failure supplies a corrected square, with no such exponent.

The project's [Kummer/cohomology definitions](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_GroupCohomology_Kummer.lean) are relevant to the unknown quadratic twist. We only need the involution case of Hilbert 90 and a fixed-field identity. [QuadraticLift.lean](QuadraticLift.lean) proves both directly in the present toolchain. If $u\tau(u)=1$ use $a=1+\tau(u)$ unless $u=-1$, in which case take $a=\tau(x)-x\ne0$. Then $\tau(a)=ua$. This avoids a dependency on a different Lean version. No Anthropic proof module was imported.

## Scope of the review

The search covered public Lean repositories under openai and anthropics, the OpenAI manuscript catalogue, history and selected comparator and proof files, and the Anthropic catalogue, Fermat proof path and relevant source definitions. A catalogue entry, a challenge statement and a checked proof have different status. The previous ABC build and the new [height log](price-review-checks.txt) and [algebra log](composite-density-checks.txt) describe what the project actually checked.
