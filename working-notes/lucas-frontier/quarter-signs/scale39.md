# A smaller Lean-verified uniform Lucas cutoff

[Statement](Scale39.lean) · [Double logarithms](DoubleLog39.lean) · [Changes](scale39.patch) · [Checks](scale39-checks.txt) · [Prior art](literature39.md) · [Separate spectral draft](spectral39.md)

Use $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$ for nonzero coprime integers $P,Q$ with $P^2\ne4Q$ and no zero $U_j$ for $j>0$. Put
$$
 b=2^{\lceil 10^{970}/\log 2\rceil},\qquad N=2^{1443 b^{100}}.
$$
For **every** $n\ge N$ there is an odd prime $p\nmid Q(P^2-4Q)$ dividing $U_n$ exactly once and dividing none of $U_1,\ldots,U_{n-1}$. Here $\log$ is natural. The public Lean statements are **Granville.Scale39.exactTail**, **doubleExp** and **recurrence**. The last spells out the conditions for the slightly larger integer cutoff $10^{10^{5\cdot10^{971}}}$.

## Which digits changed?

If $D(x)$ counts decimal digits, then $D(D(N))=972$. The analogous number for [the previous bound](scale38.md) was 1,032. Indeed
$$
 10^{972}<\log\log N=100\log b+\log(1443\log2)<10^{972}+77 .
$$
The Lean proof gives this interval. Its conversion to decimal digits follows since $\log_{10}D(N)$ differs from $\log\log N/\log 10$ by less than one, with rational bounds in [the audit](audit39.py). Even the number of digits of $N$ is still extraordinarily large.

## What changed in the proof?

The [previous argument](scale38.md) pays for a packet of dimension $r\le S$ at scale $S\ge10^{10}$. The radius estimate in **MatchedScales** needs
$$ S^{-7}+4\beta r^2\le S^{-6}. $$
With $\beta=S^{-9}$ the left side is at most $5S^{-7}$. This allows a larger error than $S^{-10}$ and saves a power of $S$ in the subsequent leakage cost. Trying $S^{-8}$ fails at $r=S$. Thus this particular route to compression has a genuine limit for pure integer powers.

| Parameter in the [budget](Scale39.lean) | Previous | Revised |
|---|---:|---:|
| Exponent of inverse tolerance | 10 | 9 |
| Follow-on leakage exponent | 11 | 10 |
| Horizontal exponent | 17 | 16 |
| Inverse vertical exponent | 33 | 31 |
| Mask exponent | 89 | 84 |
| Hub exponent | 102 | 96 |
| Exponent inside the digit requirement | 103 | 97 |

The revised net error comparison is $3-S^{70}/2+1002S^{53}+S^{69}+S^{21}\le-S^{69}$. The comparison term is $S^{84-2(31)}=S^{22}$, paying for $S^{17}S^5$. The hub bound costs at most $\exp(3S^{96})$, covered by $\exp(S^{97})$. The remaining inequalities are in the patch. The restricted integer optimization in **budgetMinimum** reaches 97. This is a limit of that model only. The [spectral argument](spectral39.md) bypasses this model entirely and has separate proof obligations.

## Verification

Follow [the prior environment instructions](scale38.md#reproduction-and-attribution), using Lean 4.34.1, the same **build**, **out**, **lucas**, **effective**, **construction** and **above** with the pinned [OpenAI math source](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean) (Apache 2.0) and generated [LucasPrice files](algebraic-price.py). Apply this variant directly to the original sources. Use a separate Lean process from other variants, which share declaration names.

~~~sh
export LEAN_PATH="$out:$LEAN_PATH:$lucas:$effective:$construction:$above"
python3 audit39.py
python3 check-scale39.py "$build" "$out"
lean Spectral39.lean
~~~

The [driver](check-scale39.py) verifies the [manifest](scale39.sha256) before building and replaying. The [recorded run](scale39-checks.txt) used grouped kernel replay with the same replayFromImports function, checked the compiled sources against a fresh driver preparation, and separately checked the three lemmas for the draft. No spectral input enters Scale39. The prior-art comparison is discussed separately because formal verification and mathematical priority are distinct questions.
