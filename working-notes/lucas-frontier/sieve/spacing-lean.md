# The dyadic correction in Lean

The paired test in [the spacing argument](spacing.md#5-when-the-sieve-leaves-no-cells) asks whether a sign vector can equal an arithmetic target. The target involves ordinary modular inverses. Its original expression involves division in characteristic two at roots of unity. The following equality connects them for every odd conductor, including those with repeated prime factors.

Let $K$ be any field of characteristic two, $N$ odd, $\xi\in K$ a primitive $N$th root, and $N\nmid a$. Identifying parity bits with elements of $K$, Lean proves

$$
\sum_{0\le i<N,\ (i,N)=1}
\frac{\xi^{2i}}{\xi^{ia}+\xi^{-ia}}
=
\sum_{\substack{h\mid N,\ 1<h,\ (h,a)=1\\ N/h\,\text{squarefree}}}
|a^{-1}|_h.
$$

Here $|x|_h$ is the magnitude of the least absolute residue. There is no requirement that $a$ itself be a unit modulo $N$.

## The proof

1. [Transform.lean](Transform.lean) uses the one exceptional step of the folded sign $W$ at the midpoint. Multiplying adjacent differences by successive powers and summing gives the finite transform. Substituting its value into the left side produces a weighted sum of Ramanujan sums.
2. [Ramanujan.lean](Ramanujan.lean) proves the Ramanujan sum formula by Möbius inversion on the gcd and an explicit bijection onto multiples of each divisor. Geometric sums leave only $h\mid1+ax$. The factor $h$ becomes one since it is odd. The factor $\mu(N/h)$ becomes one exactly when $N/h$ is squarefree.
3. [Lifts.lean](Lifts.lean) sums $W$ over each residue class modulo $h$. Increase the number $m$ of lifts from $m$ to $m+2$. Each old folded magnitude increases by $h$ at the new interior position. The two new endpoints sum to $h$. Thus the total change is $(m+1)h$, even. [Correction.lean](Correction.lean) assembles the divisor calculation.
4. [Inverse.lean](Inverse.lean) proves that a solution of $1+ar\equiv0\pmod h$ implies coprimality, proves existence for coprime arguments by the Chinese remainder theorem, and reduces the residue sum to any one solution in range. [PairedSpacing.lean](PairedSpacing.lean) passes from the negative inverse to the usual inverse and drops $h=1$.

For example at $N=45$, only $h=3,9,15,45$ have squarefree quotient. At $a=5$ only $3,9$ admit an inverse. Both inverses equal two, with folded magnitudes one and two respectively. Their total parity is one.

## Gluing two congruences

[ResidueGlue.lean](ResidueGlue.lean) proves a separate arithmetic step. Suppose $N>0$ has two distinct prime factors $p,r$ with $p^2r^2\mid N$. If the integer $T$ reduces to one of $-1,0,1$ modulo $N/p$ and also to one of $-1,0,1$ modulo $N/r$, then $T$ reduces to one of those three values modulo $N$. The lemma works for even $N$ too.

Write $N=mpr$. The two representatives differ by a multiple of $m$, and $m\ge pr>2$, so they agree. After subtracting this common representative, divide by $m$. Divisibility by $p$ and by $r$ gives divisibility by $pr$. The general lemma `glueShort` needs only coprime factors and a difference of magnitude less than $m$. The theorem `threeResidueGlue` derives these hypotheses from the two prime squares.

## Scope and replay

The central theorem `FirstPrimes.Spacing.traceCorrection` ends at the finite sum over solutions $r$ with $1+ar\equiv0$. Its hypotheses are precisely oddness, a primitive root in the given field and $N\nmid a$. The theorem `positiveInverse` rewrites this result using any function certified to return in-range inverses at coprime inputs. The theorem `pairedSpacing` applies both results to $a,a+M$ for $0<a\le a+M<N$ (also allowing $M=0$). It assumes equality of the two-row sign sum and the two unfolded field sums. The separate lemma `paired` cancels an offset common to two expanded rows.

The identification of the unfolded field sum with the arithmetic local trace and the reciprocity argument producing the paired hypothesis remain paper arguments. The lattice bound, the search over cells and the conclusion about Lucas witnesses are outside this formalization.

From this directory run

```sh
bash verify_spacing.sh
```

The script uses the repository Lean project at `../../lean` by default. Set `LUCAS_LEAN_DIR` to an alternative compatible project. With Lean and compiled mathlib already on the paths, use `LUCAS_PREBUILT=1`. The script builds in a temporary directory with warnings treated as errors. On Lean 4.24.0 [SpacingChecks.lean](SpacingChecks.lean) printed only `propext`, `Classical.choice` and `Quot.sound` for all 20 declarations.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the formalization, exposition and verification.
