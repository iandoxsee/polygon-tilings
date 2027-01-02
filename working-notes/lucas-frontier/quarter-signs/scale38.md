# A uniform bound for simple primitive prime divisors of Lucas sequences

[Lean statement](Scale38.lean) · [Size comparisons](DoubleLog38.lean) · [Changes to the proof](scale38.patch) · [Independent calculation](audit38.py) · [Check log](scale38-checks.txt)

## Theorem

Let $P,Q$ be coprime nonzero integers with $P^2\ne 4Q$. Define

$$
 U_0=0,\qquad U_1=1,\qquad U_{j+2}=P U_{j+1}-Q U_j
$$

and assume $U_j\ne0$ for every $j>0$. Write $\log$ for the natural logarithm. Define

$$
 b=2^{\lceil 10^{1030}/\log 2\rceil},\qquad N=2^{1443 b^{100}}.
$$

For every integer $n\ge N$ there is an odd prime $\ell$ with

$$
 \ell\nmid Q(P^2-4Q),\qquad
 \ell\nmid U_j\quad(0<j<n),\qquad
 \ell\mid U_n,\qquad \ell^2\nmid U_n.
$$

The same $N$ works for every admissible pair, including either sign of the discriminant. There is no restriction on the factorization of $n$. In particular every index in any consecutive interval above the bound satisfies the odd-multiplicity rule. The question for all $n>30$ remains open in this work.

The exact cutoff obeys

$$
 10^{1032}<\log\log N<10^{1032}+77.
$$

Thus a convenient sufficient condition is $\log\log n\ge10^{1032}+77$. A version using only integer powers is $n\ge 10^{10^{5\cdot 10^{1031}}}$. The Lean declarations **Granville.Scale38.exactTail**, **doubleExp**, **uniform** and **recurrence** give these formulations. The last expands all coefficient and prime conditions.

## How this changes the previous bound

| Quantity | [Previous construction](scale37.md) | This construction |
|---|---:|---:|
| Witt length $s$ | $\lceil e^{320}\rceil$ | $10^{10}$ |
| Allowed $\epsilon$ at the chosen parameters | $1/100$ | $1/26$ |
| Mask budget $B$ | $s^{200}$ | $s^{89}$ |
| Exponent $d$ in the requirement $b\ge e^{s^d}$ | 215 | 103 |
| Number of digits in the decimal digit count of the cutoff | 29,882 | 1,032 |

The bound is still too large for enumeration. The change comes from three estimates that can be used together. We leave less slack in the auxiliary polynomial, reduce the loss when extracting coefficients and balance the powers in the transport construction. The following is a guide to the changes in the [Lean patch](scale38.patch). The earlier arithmetic reduction is described in [Effective Granville](effective-granville.md).

## 1. Count only feasible equations

Consider the simultaneous auxiliary polynomial in the three coordinate systems. Let $D$ be its homogeneous weight, $A=\epsilon D$, $M$ the center of the first coordinate's weight in the positive slots and $u$ that weight minus $M$. Once the positive-slot monomial is fixed, the old injection records a violating equation by its power $e$ and a positive integer mark $j$.

We ask for first-coordinate weight at least $(1/2-0.997\epsilon)D$ and, after the $e$th power substitution, base exponent at least $((e-1)/2-1.499\epsilon e)D$. In the notation of **Count.Encoding** the inequalities including integer rounding are

$$
\begin{aligned}
 e=1 &\ \Longrightarrow\ j\le -u-A/4,\\
 e>1 &\ \Longrightarrow\ j+Ae/2\le u.
\end{aligned}
$$

Indeed $M\ge (1/2-0.745\epsilon)D$, $M\le D/2$, and $A\ge10000$. The differences $0.997-0.745=0.252$ and $1.499-0.997=0.502$ cover the rounding cost of one unit in each case.

For $u<0$ only the first line can contribute. If its right side is positive, $A(-u-A/4)\le u^2$ by completing a square. For $u\ge0$ only the second line can contribute. Put $r=\lfloor 2u/A\rfloor$. Including even the extra row $e=1$ in the upper bound gives

$$
 A\sum_{e=1}^r\left\lfloor u-\frac{Ae}{2}\right\rfloor
 \le Aru-\frac{A^2r^2}{4}\le u^2 .
$$

The triangular region replaces a rectangle. The cost per system is now at most $u^2/A$, down from $2.016u^2/A$.

Let $H_s=\sum_{i=1}^{s-1}1/i$. Take $R=(1/2-0.74\epsilon)D/H_s$. The center lies between $(1/2-0.745\epsilon)D$ and $R H_s$ by the rounding estimate in **Count.Concentration**. The variance bound remains $5R^2/3$. We use the sufficient condition

$$
 \epsilon(\log s+1.28)\ge0.93,\qquad 0<\epsilon\le1/26 .
$$

It implies $\epsilon\log s\ge0.88$ and hence $0.88R\le A/2$. Consequently $1.28R<0.74A$ and

$$
 0.93R\le\epsilon(H_s+1.28)R< A/2.
$$

The three variance charges together are at most $5R^2<1.48A^2\le A(D-2M)$. The strict inequality leaves a nonzero solution to the linear equations. At $s=10^{10}$ and $\epsilon=1/26$, the elementary estimate $\log 10\ge2.29$ suffices.

**Checking the smaller slack.** Differentiation and degree restoration must still deliver the original directional conclusion. The total lost weight $L$ is at most $6p^{s-1}$ at the restored degree $D=T p^{s-1}$, where $p$ here is the auxiliary characteristic. We require $6000s\le\epsilon T$ so that $1000sL\le\epsilon D$. This fits both gaps $1-0.997$ and $1.5-1.499$. The specialization proves the stronger degree requirement from the scale condition and $T\ge s^6$ with the degree adjustment in **Effective.Line.Specialization**. This check is essential to using the triangular count.

## 2. Keep the radical margin positive

Here $T$ is the probe degree and $J$ the truncation order. The estimate $J\le\epsilon T/1000$ and $\epsilon T\ge10^6$ give

$$
 3J+1\le0.015\epsilon T .
$$

Thus the coefficient of $\epsilon$ in the loss for the retained powers drops from $3$ to $2.015$. We take $E=\lceil12/\epsilon\rceil=312$ so the factorization still contains the exponent 300 used for the archimedean estimates. The resulting lower bound for the normalized logarithmic radical is

$$
 0.982-6(2.015)\epsilon=0.517.
$$

For comparison, a failure of the simple-prime rule gives the [upper bound](Discard.lean) for twice the radical. Write $n=mk$ as in [the split](ExplicitSplit.lean), and $h\ge1/3$ for the root-ratio height. In units of $kh$ the main term costs one, the old-prime sum including its additive six costs at most $0.02$, and the logarithmic terms cost at most $1/(300h)\le0.01$. Thus failure forces a normalized radical at most $0.515$. This contradicts the strict lower bound above. The argument uses the split with small losses instead of the more economical split in [Height27](height27.md), whose larger loss would exhaust the new margin.

## 3. Balance the exponents

The key compression is to reduce the geometric scales and both mask budgets together. The proof uses an input log-cardinality budget $s^{89}$, an output multiplier $s^{17}$, a horizontal scale $s^{17}$ and a vertical scale $s^{-33}$. The comparison term per channel is now $s^{89-2\cdot33}=s^{23}$, enough for the cost $s^{18}s^5$. The error comparison in **LucasPrice.Cost.TailResult** becomes

$$
 3-s^{74}/2+1002s^{56}+s^{73}+s^{22}\le-s^{73}.
$$

With the transport hub between $s^{102}$ and $2s^{102}$, $b\ge\exp(s^{103})$ pays for the exponential cost of that step. The other height scale still satisfies $X\ge\exp(b^{100})$ and the target log-height is $H=X^{1000}$. The field estimate needs $\log n\ge75 b^{100}$, which is covered by $n\ge N$.

**Which exponents are forced?** For a precise limited statement write $\beta=s^{-v}$, $\lambda=s^{-w}$, $\kappa=s^q$. Let $g,t,m,h,d$ denote the exponents of the horizontal scale, inverse vertical scale, input budget, hub and digit requirement, respectively. The following integer inequalities suffice for the comparisons of powers just discussed, with a spare power where a constant has to be absorbed.

$$
 q\ge v+1,\quad h\ge m+q+2,\quad m+g\ge h+4,\quad
 t\ge g+v+w+1,\quad m\ge2t+g+6,\quad d\ge h+1.
$$

Eliminating variables gives $d\ge4q+2v+2w+29$. At $(v,w,q)=(10,5,11)$ the minimum in this model is 103, attained by $(g,t,m,h)=(17,33,89,102)$. See **budgetFloor** and **budgetMinimum**. The actual transport inequalities are checked separately in the patch. This optimization says nothing about the optimal exponent in a different system of inequalities.

In addition **heightFloor** proves $10^{1032}<\log\log H$ for every setup using the new interface. This is a restriction on the construction. It gives no lower bound on the size of a possible Lucas exception. A substantial further improvement would require relaxing the error or mask requirements, changing the geometric comparison, or reducing the minimum Witt length.

## 4. Size and independent checks

Because $10^{1030}\le\log b<10^{1030}+\log2$,

$$
 \log\log N=100\log b+\log(1443\log2).
$$

This gives the interval of width 77 in the theorem. [DoubleLog38](DoubleLog38.lean) also proves $10^{10^{10^{1031}}}<N\le10^{10^{5\cdot10^{1031}}}$.

For the digit comparison let $D(x)=\lfloor\log_{10}x\rfloor+1$. At both cutoffs $\log_{10}D(x)$ differs from $\log\log x/\log 10$ by less than one. For the [previous cutoff](scale37.md), $99e^{68800}/\log10<\log_{10}D(N_{\rm prev})<101e^{68800}/\log10$. Indeed the old $s$ satisfies $e^{320}\le s<e^{320}(1+10^{-6})$, so $e^{68800}\le s^{215}<1.001e^{68800}$. Its digit parameter has logarithm in $[s^{215},s^{215}+1)$, and the previous outer exponent lies between $1000 b^{100}$ and $1002 b^{100}$ before rounding. These estimates leave more than enough room for the two unit rounding errors. [audit38.py](audit38.py) checks the decimal boundaries with rational intervals for logarithms. It also checks the numerical inequalities used in the construction. No numerical script is an assumption of the Lean proof.

## Reproduction and attribution

The [patch](scale38.patch) applies to original sources, independently of the earlier cutoff patch. It adapts the [OpenAI math Lean development](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean) at a2bbc6fd79ca59f967fa6599169d1e688ca75185 (Apache 2.0), the generated [LucasPrice variant](algebraic-price.py) and this project's Lucas modules. The new constants are proved here for this application. Upstream overview comments describe the original estimates.

Use Lean 4.34.1 and the [AboveThirty build instructions](effective-granville.md#verification). Keep **build** set to the pinned lean directory, **out** to the generated LucasPrice parent and **above** to the output of check-above-thirty.sh. In the same shell, from this directory, run

~~~sh
export LEAN_PATH="$out:$LEAN_PATH:$lucas:$effective:$construction:$above"
python3 audit38.py
python3 check-scale38.py "$build" "$out"
~~~

The [driver](check-scale38.py) prepares isolated copies, redirects imports and verifies the [source hashes](scale38.sha256). Use **--prepare-only** to check this stage alone. The full command compiles the 125 affected modules and two new files, then replays the declarations with leanchecker. The recorded run used staged compilation and grouped calls to the same replayFromImports function. The variant retains original declaration names, so use it in a separate Lean process from the baseline. The [log](scale38-checks.txt) records the checks within Lean's trust model.
