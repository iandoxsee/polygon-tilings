# How far the positive margin goes without the ABC threshold

[Universal inequality](Margin28.lean) · [Explicit consequence](Pressure28.lean) · [Stress test](PressureAudit28.lean) · [Arithmetic](height28.md) · [Spacing](audit28.md) · [Geometric audit](margin-audit28.md) · [Kernel checks](pressure-checks.txt)

**The odd-multiplicity rule above 30 remains open.** We can now say how unusual a counterexample would have to be without waiting for an ABC theorem to apply. The proof works with every index factorization. An independent check identifies the information that the numerical estimate discards.

## Statement

Use the [same assumptions as the finite reduction](finite-box.md). The integer pair $(P,Q)$ defines $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. The companion $V$ starts at $2,P$ with the same recurrence. Let $\alpha,\beta$ be the two roots of $X^2-PX+Q$, and write

| Symbol | Meaning |
|---|---|
| $n$ | Index, an integer greater than 30 |
| $H$ | Larger of $|\alpha|,|\beta|$ |
| $\varphi$ | Euler's totient $\varphi(n)$ |
| $d,q,u,v$ | $|P^2-4Q|,|Q|,|U_n|,|V_n|$, respectively |
| $C$ | The lcm of $|U_{n/p}|$ over primes $p$ dividing $n$ |
| $a,b,c$ | Divide $v^2,4q^n,du^2$ by their common gcd and order so $a+b=c$ |
| $R$ | Radical of $abc$, the product of its distinct prime factors |
| $G$ | $\log(c/R)$, with natural logarithms |

Suppose there is **no primitive prime of multiplicity exactly one**. A failure of the desired odd-multiplicity rule implies this hypothesis. For every positive integer $m$, put

$$
 E_m=\frac{n-\varphi}{2m}+4m\log 2+\log 2.
$$

Then [margin](Margin28.lean) proves, with no lower bound on the height of the triple,

$$
 \boxed{(\varphi-6)\log H\ \le\ 2G+E_m+6\log 2.}
$$

In particular the margin is positive for $n>30$. Positivity alone cannot force a contradiction because $G$ can be positive. The second inequality proved in the same theorem retains the term involving $\log c-2n\log H$.

Choosing $m=\lfloor\sqrt n/2\rfloor+1$ costs at most $2.4\sqrt n+8.7$ for $E_m+6\log 2$. In the [previous estimate](RationalBudget.lean) the corresponding loss in the bound on twice the log radical included $2n+11$. The new estimate also removes the multiplier $n$ in the squared radical inequality.

**Consequence.** If $n\ge10000$, or $|P|\ge 2e^7$, or $|Q|\ge e^{14}$, every failure forces both

$$
 \frac{c}{R}\ \ge\ 2^{\varphi/24},
 \qquad
 R\ \le\ c^{\,1-\varphi/(24n)}.
$$

[Pressure28](Pressure28.lean) proves the logarithmic forms and explicitly identifies the triple with the normalized Lucas quantities. The value 10000 is a sufficient threshold for this simplified estimate. It places no upper limit on the argument and gives no claim that those indices are settled. The first inequality with $E_m$ applies throughout the smaller region too.

For example, if $\varphi(n)=2400$ and any of the three sufficient hypotheses holds, a failure requires $c/R\ge 2^{100}$. This is a necessary test on one triple. It gives no contradiction until one has a competing upper bound for that ratio.

## Where the square-root error comes from

[Audit28](Audit28.lean) identifies $|U_n|/C$ exactly with the absolute value of the homogeneous cyclotomic factor of order $n$. Consequently
$$
 \sqrt d\, C = \prod_{j\mid n,\ j<n} |F_j(\alpha,\beta)|,\qquad
 F_j(x,y)=\prod_{\zeta\ {\rm primitive\ of\ order}\ j}(x-\zeta y).
$$
Here $j=1$ supplies $\sqrt d$. Bounding every linear factor by $2H$ separately would introduce a factor of two tens of thousands of times at a large index. We retain the product instead.

1. Choose $|\alpha|\ge|\beta|$ and stretch $\alpha$ to $s=e^{1/m}\alpha$. For every root of unity $\zeta$,
   $|s-\zeta\beta|\ge e^{1/(2m)}|\alpha-\zeta\beta|$. Squaring reduces this to the nonnegativity of $(e^{1/m}-1)(e^{1/m}|\alpha|^2-|\beta|^2)$. See [Stretch28](Stretch28.lean).
2. Put $g_j=\log|s^j-\beta^j|-j\log|s|$. The triangle inequalities give $|g_j|\le-\log(1-e^{-j/m})$. For $k=2m$, the elementary estimate $e^x\ge1+x+x^2/2$ bounds this by
   $w_j=\log((j+k)/j)-\log((j+2k)/(j+k))$.
3. Each $w_j$ is nonnegative. Summing over any divisors is bounded by the sum over all $1\le j\le n$. The shifted logarithms cancel, leaving at most $\log\binom{2k}{k}\le 2k\log 2$. Möbius inversion therefore bounds $|\log|F_n(s,\beta)|-\varphi\log|s||$ by $4m\log 2$. This is [Envelope28](Envelope28.lean).
4. Divide $|s^n-\beta^n|\le2|s|^n$ by this last factor using its lower bound. Undo the stretch on the $n-\varphi$ remaining linear factors. [Product28](Product28.lean) gives
   $\log(\sqrt d\, C)\le(n-\varphi)\log H+E_m$.

## Applying the estimate

The [trace argument](Quality28.lean) proves
$$
 R^4\le64c^3 q^4 d^3 C^2.
$$
Use $q\le H^2$, $d\le4H^2$ and group $dC^2$ together. The result is
$$
 4\log R\le3\log c + (2n-2\varphi+12)\log H+2E_m+10\log 2.
$$
The simultaneous sum and difference of the two root powers give $H^{2n}\le4c$, proving the stated margin. These estimates include complex conjugate roots.

For the explicit consequence, [Slope28](Slope28.lean) proves $n^5\le128\varphi^6$ by the totient product. The local cost at primes $p\ge5$ is controlled by $p^5\le(p-1)^6$. The factors at 2 and 3 cost at most 32 and 4 respectively. This gives $\varphi\ge9\lfloor\sqrt n\rfloor$ above the stated index threshold, and $3\varphi\ge5\lfloor\sqrt n\rfloor$ throughout. Combine with [the uniform floor](Height28.lean) $H^2\ge2$ or the coefficient hypothesis. In both cases $E_m+6\log2\le(5\varphi/6-6)\log H$. The two stated bounds follow using the two inequalities in [Margin28](Margin28.lean).

## What breaks, and what survives

**The reverse implication is false even inside the range of the simplified theorem.** [PressureAudit28](PressureAudit28.lean) checks the admissible input $P=13896,Q=-1,n=32$. It meets the large coefficient condition and has $\varphi=16$. Its own reduced triple satisfies $R^{48}<c^{47}$ and $2^{16}R^{24}<c^{24}$. These are both strict versions of the necessary tests. Yet the term has an odd-multiplicity primitive prime. This input tests the logic of the reduction. It contributes no family of indices to a coverage count.

The [independent audit](margin-audit28.md) gives further Lean certificates where even the pre-logarithmic numerical bounds are strict. Its geometric optimality result is a paper argument for the specified weighting of marked points only.

**Exact divisibility retains the distinction.** For the stronger simple-prime rule, [Exact28](Exact28.lean) proves that failure is equivalent to $\operatorname{rad}(u)^2\mid d C u$. For the odd rule the [clean square test](audit27.md) remains exact. [Lift28](Lift28.lean) proves that any hypothetical odd-rule failure forces a gap between it and any other failure in the same normalized coefficient class. Among $M$ lifts from modulo $M$ to modulo $M^2$, at most one can fail when $M$ is any product of distinct primitive primes at the first failure. The surviving class contains the initial pair. A proof of emptiness must still exclude that possibility.

**The finite box now works for the stronger rule.** [Strong28](Strong28.lean) and [FiniteSimple28](FiniteSimple28.lean) reuse effective ABC and the earlier index theorem to prove the same coefficient rectangle and an integer-only finite decision for exact multiplicity one. This separate conclusion still uses the immense cutoff. Neither finite calculation has been evaluated.

## Verification

After building [the previous reduction](finite-box.md), put its output and dependencies on `LEAN_PATH` and run `sh check-pressure.sh` under Lean 4.34.1. [Check log](pressure-checks.txt) includes the theorem axiom reports and the kernel replays. The main margin uses elementary estimates and Möbius inversion. Its use of the rational radical definition shares imports with the effective ABC development, but the proof invokes no ABC bound.
