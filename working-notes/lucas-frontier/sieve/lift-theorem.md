# The Lean proof of the fold and the two-thirds deduction

**Verification status.** The finite argument that handles a shared prime is now checked through the last fold. The periodicity theorem uses an exact comparison law on a finite range. The two-thirds deduction uses five earlier estimates as explicit hypotheses. The [paper draft](rough-lift.md) still supplies the steps between these two theorems.

## Why a common factor matters

We compare a numerator and a denominator by folding the larger slope around an even multiple of the smaller one. For example, the slopes $34,19$ give $|34-2\cdot19|=4$. Do the same operation on the entries themselves. When the entries share a prime, we cannot cancel one of them as a unit modulo the other. A rounding error at a boundary could then reverse the answer.

![The five folds of a pair divisible by seventeen](lift-theorem.svg)

[SharedExample.lean](SharedExample.lean) uses $d=11$, $R=17$, $t=10121$ and initial entries $34t,19t+22$. The proof checks the actual walk and the period $1496$. Independently of the comparison law it proves absence of ties for all positive states, both orientations, every $M$ and every position from 1 to 9. These are test inputs for the fold. No Lucas sequence is inferred from them.

## What is proved about every path

Let $d=gf$ with $g$ a power of two, $f>3$ odd. Write $L=2gR$, $E=2dg$ and $\Delta=LE$. At the final lifted level the first pair after folding has the form $(Lt,x)$, where $x=ut\pm E$ and $u$ is odd with $0<u<L$.

1. [Choice of progression](LiftChoice.lean). One can choose $C=g$ or $2g$ even so $f$ divides neither $C-1$ nor $C+1$. The congruences for $R$ give a reduced residue class. The two test bases have compatible congruences. If the prime divides both entries, the folded slope has the form $jR\pm C$ with $j$ odd, $0<j<2g$. Obtaining a prime in the required interval still uses the external prime-counting theorem.
2. [Early folds](PerturbLift.lean). While a slope is large, track it as $yR+bC$. For the next slope $z=t'R+wC$, the determinant gives $sw-zb=\pm2gR$ where $s=yR+bC$. This bounds $w$ directly. The condition **$R>8gC$** suffices for this transition. The original paper argument controlled a perturbation of order $g^3$. The new condition is at most quadratic in $g$ and does not change the exponent in the endpoint bound.
3. [Small slopes](TailSlope.lean). After the transition at $2gC$, an odd normalized slope can only be $1,C-1,C+1$. This uses the [previous arithmetic lemma](RoughLift.lean). Combining the two phases, any slope $s$ that is an odd multiple of $d$ must satisfy $2s\ge R$.
4. [Actual values](AffineFold.lean) and [no ties](BoundaryFree.lean). A tie implies $b\mid\Delta d y$ for denominator $b$ and position $y$. The size inequalities force the prime to divide both entries and the corresponding slope to satisfy $2s<R$. The contradiction works on walks of arbitrary length. See `noFoldTie`.
5. [Termination](FinishFold.lean). The affine values follow the signs chosen on slopes. At slope zero the last constant $c$ divides $\Delta$ and is a multiple of $2d$. On shifting $t$ by a multiple of $2\Delta$, the same path works with the same constant and final numerator modulo $2c$.

## What the comparison input buys

[StrictLift.lean](StrictLift.lean) counts positive odd $y\le Y$ prime to $M$, modulo two. The strict test for numerator $a$ and denominator $b$ asks for a signed integer $z$ with
$$
 zM+ay\equiv b\pmod{2b},\qquad d|z|<br.
$$
[MixedCompare.lean](MixedCompare.lean) uses the same congruence for the original test, with $|zM+ay|\le bZ$ instead. Away from ties the original and strict answers agree if $b|dZ-rM|+daY<M$. This statement includes negative representatives.

[The main finite theorem](LiftTheorem.lean), `strictLiftPeriod`, proves that the strict count at $(x,Lt)$ equals that at $(x+uh,L(t+h))$ for $2\Delta\mid h$. It uses [the descent](PeriodicFold.lean), the displayed scale and residue hypotheses in the source, and a finite box of size $B\ge L(t+h)+\Delta$. Here $B$ denotes the box size, unlike the least prime factor in the paper. There are two requirements on this box.

* The original counts agree under swapping $a,b$ for all opposite-parity entries $1\le a,b\le B$.
* $B|dZ-rM|+dBY<M$.

The proof obtains periodicity from these conditions. It assumes neither periodicity nor strict-count symmetry. The application still needs the [arithmetic comparison](cross-gaps.md) to supply original-count symmetry in the chosen box. The finite theorem treats the final lifted level. The synthesis over lifts, earlier dyadic levels, filtered descent, prime-distribution input and reciprocal-phase argument have not been combined in Lean to prove the short-list estimate.

## What the endpoint theorem says

[EndpointGap.lean](EndpointGap.lean) uses the project's [definition of an odd primitive divisor](../../lean/FirstPrimes/Transfer.lean). The library uses the recurrence with a plus sign, so the second argument is $-Q$. The witness prime must avoid $P^2-4Q$, first divide at the given index and have odd valuation there.

For $m=pq$, $5\le p<q$ primes, Lean proves the exact signed block inequalities $qY\le X<q(Y+2)$. If $X\le m^{2/3}$ forces $q\le X$, a possible violation forces $p\ge m^{1/3}$. In that range the short-list estimate and $qp^{1/3}\ge m^{2/3}$ give $X>m^{2/3-\eta}$. No growth comparison between $p$ and $q$ is used.

The theorem `witnessAtEnds` combines uniform thresholds for the following five paper inputs.

| Hypothesis | What a missing witness would imply |
|---|---|
| `constant` | Both constant cutoffs are excluded |
| `evenGap` | The even-valuation case stays away from both ends |
| `zeroEnd` | The odd-valuation case stays away from zero |
| `edge` | $q\le X$ whenever $X\le m^{2/3}$ in the interior odd-valuation case |
| `shortList` | $Y>m^{-\delta}p^{1/3}$ when $p\ge m^{1/3}$ in the odd-valuation case |

For every $\eta>0$ the conclusion is uniform for sufficiently large $m$ within the stated scope. With $h=(m-1)/2$, a witness exists if $K\le m^{1-\eta}$ or $h-K\le m^{2/3-\eta}$. The scope uses coprime nonzero coefficients with nonreal roots and $Q\equiv2\bmod4$, indices $2^cp^aq^b$ with $a,b\ge1$ and $c\ge0$, excluding $m,2m,4m$. The graph of the fold and the old-valuation predicate are parameters. Their arithmetic interpretation and the five inputs remain proof obligations. This is a conditional deduction.

## Reproduce

From this directory, with the [Lean project](../../lean/README.md) and its pinned toolchain installed, run

```bash
set -o pipefail
bash verify_lift_theorem.sh | diff - lift-theorem-lean.txt
```

The [runner](verify_lift_theorem.sh) builds the local proof modules in a temporary directory. The [report](lift-theorem-lean.txt) lists 38 axiom checks, including four from the previous file. These checks report logical axioms. An explicit hypothesis of a theorem does not appear in its axiom list.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the mathematics, Lean proofs and verification.
