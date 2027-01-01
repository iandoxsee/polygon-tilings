# An explicit Granville bound and a reduction for every index above 30

[Uniform theorem](EffectiveGranville.lean) · [Sharper bound](ExceptionWindow.lean) · [Odd-multiplicity reduction](AboveThirty.lean) · [Lean log](above-checks.txt) · [Independent check](audit-power.txt)

For $U_0=0$, $U_1=1$, $U_{n+2}=P U_{n+1}-Q U_n$, take coprime nonzero integers $P,Q$ with $P^2\ne4Q$ and $U_j\ne0$ for every positive $j$. These are the [admissibility conditions](RealContact.lean). No sign condition is needed.

**One explicit cutoff works for all the sequences at once.** Put
$$
s=2^{5800},\qquad b=2^{2s^{300}},\qquad
M=2^{110 b^{100}},\qquad N=2^{1443 b^{10000}}.
$$
For every $n\ge N$ there is an odd prime $p$ outside $Q(P^2-4Q)$ dividing $U_n$ **exactly once**, with $p\nmid U_j$ for all $0<j<n$. This is `Granville.sharpTail`, with the explicit predicate [NewPrime](LucasEndpoint.lean). In particular this proves the odd-multiplicity rule on an infinite consecutive interval. The threshold is far too large to use as a loop limit.

**For the question at 30, the reduction changes which cases need a proof.** [aboveThirty_iff](AboveThirty.lean) is an equivalence in Lean. It suffices to test the odd-multiplicity rule for every admissible pair at the following indices below $N$.

* All squarefree $n>30$.
* The following 28 indices with repeated prime factors.

~~~text
32  36  40  44  45  48  49  50  52  54  56  60  63  75  81  90
98  121  125  147  150  169  242  289  338  361  529  841
~~~

These are base cases, not counterexamples. For $M\le n<N$ only a bounded set of coefficients needs testing, specified below. **For $31\le n<M$ this reduction still quantifies over all admissible pairs.** The [earlier finiteness theorem](granville-proof.md) bounds the set of exceptions qualitatively. The present work does not give a complete finite search for them or prove the full claim above 30.

The [earlier reduction](../sieve/index-reduction.md) already identified these 28 bases. The [later drafts](../sieve/through-thirty.md) reduce their number subject to additional arithmetic inputs. The new [signed criterion](squarefree-frontier.md) gives an exact test for the squarefree part and covers two infinite families.

## Why repeated prime factors can be removed

Let $V_0=2,V_1=P$ with the same recurrence as $U$. If $n=tm$, $m>1$ and every prime dividing $t$ also divides $m$, replace $(P,Q)$ by $(V_t,Q^t)$. [PowerDescent](PowerDescent.lean) proves the new pair is admissible and
$$
U_{tj}(P,Q)=U_t(P,Q)U_j(V_t,Q^t),\qquad
V_t^2-4Q^t=(P^2-4Q)U_t^2.
$$
The two discriminants differ by precisely the square needed to keep primes of $U_t$ out of the new witness set. A primitive prime of the powered sequence at $m$ misses every $U_{tm/q}$ for prime $q\mid tm$, since every such $q$ divides $m$. The rank law then excludes every earlier positive index. Conversely a primitive prime at $tm$ misses $U_t$ and the earlier sampled terms. Dividing by $U_t$ preserves its exact multiplicity in either direction.

For instance, $72=2\cdot36$ reduces to $36$ at $(P^2-2Q,Q^2)$. A proof at 36 for all pairs covers every $2^a3^b$ with $a,b\ge2$. This is why changing the coefficients is useful. The support condition matters. For $(P,Q)=(1,-1)$, $t=2,m=7$, the primitive part at 14 is 29 while the powered sequence at 7 has $377=13\cdot29$. The prime 13 already occurs at 7 in the original sequence.

[MinimalIndices](MinimalIndices.lean) descends failures by removing one $q$ when $q^2\mid n$ and $n/q>30$. The descended index divides the original and has exactly the same prime divisors. At a minimal nonsquarefree index write $n=qm$ with $q\mid m$. Then $q\le m\le30$. A kernel computation covers these small pairs, including the second possible reductions at 72, 100 and 196. An [independent script](audit-power.py) checks the exact list and compares full primitive parts directly by stripping earlier prime factors.

## What remains to test

For each remaining index set
$$
A=|U_n|/\operatorname{lcm}_{q\mid n,\ q\ {\rm prime}} |U_{n/q}|.
$$
The [exact recurrence test](exception-audit.md) asks that $A$ be nonsquare and $rA$ be nonsquare for any prime $r\mid n$ with $n/r^{v_r(n)}\le r+1$. At most one $r$ qualifies. This is the weaker odd-multiplicity question. A cube of a primitive prime can satisfy it.

For $n\ge M$, let
$$
T(n)=\exp(1000b^{10000}-0.999999\log n).
$$
[exceptionWindow](ExceptionWindow.lean) proves that every failure of even the stronger multiplicity-one conclusion in this range satisfies
$$
n<N,\qquad |P|\le2\exp T(n),\qquad |Q|\le \exp(2T(n)).
$$
This cap applies to the coefficients at the index being tested. It is not a cap at small indices obtained by running the descent backwards.

## How the explicit proof closes

The [simultaneous transport](transport-review.md) had a single remaining arithmetic input, **TargetConstruction**. The new proof supplies it. Here are the main checks.

1. [GroupedIdeals](GroupedIdeals.lean) works with ideals of the ring of integers. Write $(a_i)=\prod_{j=1}^{300}I_{ij}^j$ for each of the three coprime entries. The finite-place requirements only ask for membership of the eventual factors in the assigned ideals. No assumption of unique factorization of elements is used.
2. [ArchProfile](ArchProfile.lean) apportions the logarithms of the ideal norms. Put all variation across embeddings into exponent 300. The product formula gives the prescribed norm in each group and the correct total at each embedding, including multiplicity two for complex places.
3. [ClearIdeal](ClearIdeal.lean) applies the [weighted Minkowski box](WeightedIdeal.lean) to $I^{-1}$. For the resulting nonzero $u$, the ideal $J=uI$ is integral. Its positive norm $r$ belongs to $J$, giving $g\in I$ with $gu=r$. The total slack in the logarithmic box bounds every conjugate of $g$.
4. [ResidualIntegral](ResidualIntegral.lean) shows $c_i=a_i\prod_j u_{ij}^j$ is integral. [JoinFactors](JoinFactors.lean) puts $R_i=\prod_j r_{ij}^j$ and $D=\prod_i R_i$. Multiply the exponent-one factor in each block by $c_iD/R_i$. The new product is exactly $Da_i$ in each block. This preserves ideal membership and the estimate at exponent 300. The total log allowance $100 E^2d(1+h+\log d)$ fits the transport budget, with $E=300$, field degree $d$ and root-ratio height $h$.
5. [EffectiveGranville](EffectiveGranville.lean) supplies the constructed factors to the previous theorem. This first gives exponent $2048b^{10000}$ for the power of two.

To sharpen it, [ExplicitSplit](ExplicitSplit.lean) and [FieldBudget](FieldBudget.lean) expose the logarithmic assumptions separately. Above $M$, $\log n\ge75b^{100}$ suffices for the field cost with the chosen split $n=mk$, and $\log k\ge0.999999\log n$. The [height criterion](HeightWindow.lean) then rules out failure as soon as $\log(kh)\ge1000b^{10000}$. Therefore failure forces $h<T(n)$, giving the coefficient bounds. At $N$ already $T(n)\le1/3\le h$. The [audit](audit-window.md) also gives a lower limit on what this field budget can accomplish, even with arbitrarily large coefficients.

## Verification

Use Lean 4.34.1 and the pinned OpenAI math revision in the [construction instructions](transport-review.md#reproduction). Rebuild the effective and construction stages from this revision to include the two strengthened modules. With the same shell variables and **construction** set to the directory printed by check-construction.sh, run from this directory

~~~sh
set -e
(cd "$build" && lake build \
  +OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification:olean \
  +Mathlib.RingTheory.DedekindDomain.Factorization:olean \
  +Mathlib.Data.Nat.Squarefree:olean)
export LEAN_PATH="$(cd "$build" && lake env printenv LEAN_PATH)"
sh check-above-thirty.sh "$out" "$lucas" "$effective" "$construction"
python3 audit-power.py
~~~

The [saved run](above-checks.txt) used the existing pinned builds, compiled modules in batches, replayed the changed modules and the seven recurrence dependencies, then rebuilt and replayed the three endpoints in a fresh output directory. The axiom reports for the endpoints contain only propositional extensionality, classical choice and quotient soundness. The independent numerical checks do not enter the proof.
