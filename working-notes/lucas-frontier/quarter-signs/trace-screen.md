# One unit covers the remaining coefficient row in the seven examples

[Sign computation in Lean](TraceScreen.lean) · [Other coefficient rows](sparse-welch.md) · [Previous treatment of negative discriminant](../sieve/squarefree-complete.md)

For each $p=73,89,127,257,337,1009,1021$ and **every admissible $P,Q$ with $Q\equiv2\bmod4$**, the odd-multiplicity rule holds at $p$ and $2p$. No bound on either coefficient is used in this row. This is a short independent proof for those examples. Its purpose is to combine with the other rows without any parity exception. The global argument is on paper.

## The trace identity

Write $d=(p-1)/2$, $\eta_i=\zeta_p^i+\zeta_p^{-i}$, $K=\mathbb Q(\zeta_p)^+$ and $B_i=P^2-Q(2+s\eta_i)$ with $s=1,-1$ at $p,2p$. At failure $B_i/B_1$ has even valuations everywhere finite. Indeed the [same odd-prime order argument](local-dimension.md#2-global-upper-bound) applies away from $2p$, all conjugates have the same valuation at the unique prime over $p$, and $B_i\equiv1+2\eta_i\bmod4$ since $P$ is odd.

Pair this ratio by quadratic Hilbert reciprocity with $u=1+\eta_2$. Both $1+\eta_1$ and $u$ are units since $1+z+z^{-1}=z^{-1}(1-z^3)/(1-z)$ for a primitive $p$th root $z$. At odd places the pairing is trivial. At two use
$$
 u=(1+\eta_1)^2\left(1-\frac{2}{1+\eta_1}\right).
$$
In an unramified extension of $\mathbb Q_2$ the Hilbert symbol of $1+2a,1+2b$ is $(-1)^{\operatorname{Tr}(\bar a\bar b)}$ with residue trace. One way to see the formula for unit $a$ is to use the norm form of $\sqrt{1+2a}-1$, which is $x^2-2xy-2ay^2$. For a norm of residue one we have $x\equiv1\bmod2$ since the generator is Eisenstein. The equation modulo four becomes $\bar y+\bar a\bar y^2=\bar b$, solvable just when the displayed trace is zero. The solution lifts with $x=1$ since the derivative after division by two is a unit. When $a$ reduces to zero the same lifting gives all $b$. We may take the first entry to be the normalized $u$.

Summing the dyadic bits gives $x_i+x_1$ where
$$
 x_i=\operatorname{Tr}_{K/\mathbb Q}(\eta_i/(1+\eta_1))\bmod2
     =[i\bmod3=3-(p\bmod3)]\quad (1\le i<p).
$$
Indeed $x_0=x_p=0$ and $x_{i-1}+x_i+x_{i+1}=1$ for $1\le i<p$ by multiplication by $1+\eta_1$ and the trace of $\eta_i$. The sequence repeats $0,x_1,1+x_1$.

## The complete real test

At embeddings indexed by $1\le j\le d$ the sign bit of $u$ is
$$
 f(j)=[p<3(2j\bmod p)<2p].
$$
The negative set of $B_1$ is a prefix or its complement by monotonicity of cosine. This includes the empty and full sets. Write $k$ for the prefix length. In the sign of $B_i/B_1$ the complement cancels. Multiplication by $a=i^{-1}\bmod p$ permutes the embeddings modulo sign, and $f$ is even. Reciprocity therefore requires the following bits to agree for all $a$:
$$
             x_{a^{-1}}+\sum_{j=1}^k f(aj)\pmod2 .
$$

Take $a=1$ as reference. In each row the other three tests suffice to contradict agreement for every $0\le k\le d$.

| $p$ | Multipliers | Inverses |
|---:|---|---|
|73|36, 2, 9|71, 37, 65|
|89|8, 3, 44|78, 30, 87|
|127|11, 37, 12|104, 103, 53|
|257|22, 6, 45|222, 43, 40|
|337|168, 166, 1|335, 67, 1|
|1009|502, 504, 10|605, 1007, 101|
|1021|43, 171, 170|95, 818, 1015|

The last multiplier at 337 just pads the list. In Lean, `start` packs three initial differences into three bits. At step $j$ we XOR with the packed sign differences. The theorem `sound` proves a successful scan excludes a zero word at every prefix length. `seven` checks the inverses and all seven scans by kernel reduction. The local norm calculation, reciprocity, and the translation to these bits are external.

## A uniform check in the real-root case

There is also a short argument without any enumeration when $\Delta>0$. It applies to **every squarefree $n>30$** with $Q\equiv2\bmod4$. Together with the [older negative-discriminant argument](../sieve/squarefree-complete.md) this explains how the row can be handled separately. The seven calculations above do not depend on that older argument.

Write $n=N$ or $2N$ with $N$ odd, $q$ its largest prime, and use the same traces and $B_i$ at conductor $N$. Now $B_i$ is totally positive. At failure any place where a factor has odd valuation lies over $q$. Indeed for a prime $l\mid N$ an occurrence forces the reduction of $\zeta_N^i$ to have trace in $\mathbb F_l$ since $l\nmid Q$. Its order $N/l$ divides $l-1$ or $l+1$, ruling out $l<q$. Elsewhere use the usual order argument and the fact that $B_i$ is a unit over two.

Take indices agreeing modulo $h=N/q$. Their automorphisms differ by inertia at $q$, so ratios have even valuations everywhere. Pair two such ratios by reciprocity. Every odd and real contribution vanishes. Since $B_i\equiv 1+2\eta_i\bmod4$, the trace pairing of the two differences of traces must be zero modulo two.

For $N=q$, use $(\eta_1-\eta_2,\eta_1-\eta_3)$. We have $\operatorname{Tr}(\eta_i\eta_j)=\delta_{ij}$ modulo two on the distinct inverse pairs, giving one instead. Indeed the trace is $c_N(i-j)+c_N(i+j)$ with $c_N$ the Ramanujan sum. For odd squarefree $N$, $c_N(a)$ is odd precisely when $\gcd(a,N)=1$, by its prime factorization.

For $h>1$, let $i_a$ equal one modulo $h$ and $a$ modulo $q$, for $a=1,2,-1$. These give three distinct inverse pairs since $q\ge5$. In the trace of $\eta_{i_a}\eta_{i_b}$ the difference term is always even, while the sum term is odd exactly when $a+b\not\equiv0\bmod q$. Thus the pairing of $\eta_{i_1}-\eta_{i_2}$ with $\eta_{i_1}-\eta_{i_{-1}}$ is again one. This proves the contradiction on paper.
