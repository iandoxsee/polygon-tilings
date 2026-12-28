---
title: "What the Lucas theorem actually asserts"
subtitle: "A specification audit and independent arithmetic checks"
author: "Ian Doxsee · Research notes for independent review"
geometry: margin=0.85in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. The statement to prove

**Verdict.** The [manuscript](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/fibonacci/unrestricted.pdf) and the new Lean proposition `Target` agree. There is a proposed written proof. Lean checks equivalent formulations and substantial parts of the argument, including both reduced sign obstructions. A proof of the entire proposition is still missing in Lean.

Fix coprime odd integers $P,C$ with $P>0$ and $\Delta=P^2+4C>0$. Define $U_0=0$, $U_1=1$, $U_{n+2}=P U_{n+1}+C U_n$. The quantifiers are
$$
 \forall (P,C)\ \text{as above},\quad \forall N\ge13,\quad
 \exists\ \text{prime }\ell,\quad\exists k\ge0
$$
such that
$$
 \ell^{2k+1}\mid U_N,\quad \ell^{2k+2}\nmid U_N,\quad
 \ell\nmid\Delta,\quad \ell\nmid U_j\quad (1\le j<N).
$$
The same $\ell$ must pass every test. Including $U_0$ in the history would disqualify every prime. A different prime may work at every index. The exponent can exceed one. A primitive prime of even exponent may coexist with a valid witness.

**Scope.** [Granville, §1 and §7](https://arxiv.org/abs/1212.6306) distinguishes characteristic primes (first appearance) from primitive primes (also outside the discriminant). The conjecture asks for an eventual bound for each nonperiodic Lucas sequence. The proposal gives a common sharp bound for this coefficient class and unrestricted index factorizations. It leaves other coefficient classes open. For odd $P,C$, $\Delta\equiv5\bmod8$. Negative $C$ is allowed when the roots remain real. Their unequal absolute values follow from $P\ne0$ and $\Delta>0$. Negating $P$ changes $U_j$ by $(-1)^{j+1}$, so either sign works.

**Concrete controls.** In Fibonacci, 5 first appears at index 5 but divides the discriminant. At 12 the term is $144=12^2$, so lowering the uniform threshold to 12 fails. At 13 the term is 233, a valid witness. For $(P,C,N)=(31,29,18)$ the prime 17 first occurs to exponent three. For $(1,21,14)$ the primitive part is $13^2\cdot421$, so 421 works and 13 does not. In the excluded Pell case $(2,1,30)$ the only primitive prime is 31, with exponent two. Lean checks these controls, including failure of the more general predicate `Lucas.Covers 30`.

\newpage

# 2. Asking the same question in different ways

**A rank test.** A candidate prime outside $\Delta$ has rank $N$ exactly when $\ell\mid U_j\Longleftrightarrow N\mid j$ for every $j\ge0$. Indeed the first positive occurrence divides every occurrence. One direction uses decimation of the recurrence. For the other, the addition formula reduces a later index modulo the first index, since the next term is nonzero modulo $\ell$ by Cassini's identity. Also $N\mid\ell-1$ or $N\mid\ell+1$ by Frobenius on the ratio of the two roots. In particular $\ell\nmid N$. The congruence alone does not imply primitivity.

**A nonsquare test with no prime witness.** For positive $x,b$ put
$$
 R(x,b)=x/\gcd(x,b^x),\quad X=|U_N|,\quad B=|\Delta|\prod_{1\le j<N}|U_j|.
$$
The valuation of $R$ is zero at every prime of $b$ and unchanged elsewhere. Thus a witness exists exactly when $R(X,B)$ is a nonsquare. In practice divide repeatedly by $\gcd(x,b)$ until the gcd is one. A single division can give the wrong decision. For $(1,35,3)$ we get $X=36,B=141$. One division leaves 12, but removing both powers of 3 leaves the square 4. This is a control below the threshold.

**A shorter history.** In $B$ retain only $j=N/r$ for primes $r\mid N$. If an excluded prime dividing $X$ and avoiding $\Delta$ appeared earlier, its first index would be a proper divisor of $N$. Every proper divisor divides one of these retained indices. Lean verifies the short and long tests separately. It also proves equivalence of the full target to the long test using the independent recurrence $W_{j+2}=P W_{j+1}-Q W_j$, with $Q=-C$, either sign of $P$, and $P^2>4Q$.

**A cyclotomic test.** Suppose an integer sequence $A$ satisfies the product identity $U_j=\prod_{d\mid j,\ d>1} A_d$ for all positive $j$. A prime witness is equivalently a prime $\ell\nmid N$ with odd valuation in $|A_N|$. In one direction primitivity eliminates all earlier factors. In the other direction the order test on the divisor product gives exact rank and equal multiplicity. Therefore $R(|A_N|,N)$ is a nonsquare exactly when the target holds at $N$. If the odd part of $N$ exceeds three, failure is also equivalent to $|A_N|=y^2$ or $qy^2$ for the largest odd prime $q\mid N$. The product identity is an **explicit input** to these Lean equivalences. The other tests do not assume it.

\newpage

# 3. Checking the proof where a counterexample is unavailable

Testing an implication only on failures could exercise it zero times. We tested the reciprocity comparison *before* the square-class assumption. Here is the identity used, with $N=2^a m$, $m>3$ odd and $\xi=\zeta_m+\zeta_m^{-1}$.

Write the element $B$ of §2 of the paper as $b+v\xi$ (local notation). Put $A=A_N$. The integer $v$ is invertible modulo $A$. In the quotient by $(B)$, $\xi$ maps to $t=-b/v\bmod A$. This quotient is generated by the integers, since $\mathcal O_K=\mathbb Z[\xi]$ and the quotient has order $A$. In particular it is $\mathbb Z/A$. For each rational prime dividing $A$, exactly one prime above it occurs in $(B)$, with residue degree one. This argument does not require unramifiedness.

For odd positive $u$ prime to $m$, odd $h$ with $m\nmid h$, set $T_0=2,T_1=t,T_{j+2}=tT_{j+1}-T_j$ modulo $A$. The real cyclotomic unit in the proof reduces to
$$
 z_h=1+\sum_{j=1}^{(u-1)/2}T_{hj\bmod m}.
$$
This finite sum avoids division by $1-\zeta^h$ at a prime where it vanishes. Let $h'=2^{-1}h\bmod m$. The predicted Jacobi symbol comparison is
$$
 (-1)^{J_m(hu)+J_m(h)} =
 \begin{cases}
 (z_h/A),&v\equiv1\bmod4,\\
 (z_h z_{h'}/A),&v\equiv3\bmod4 .
 \end{cases}
$$
The second term transports the residue symbol at $\sigma\mathfrak q$ back by $\sigma^{-1}$. In both cases $b\equiv3\bmod4$. This is a numerical consequence of the global argument, not an independent proof of Hilbert reciprocity.

**Results.** All 326,912 comparisons in 992 instances agreed. They included 45,952 with nonunit $h$, 10,788 with the largest odd index prime dividing the norm, and 163,456 with negative $C$. The counts overlap. A second computation by Euler's criterion prime by prime agreed on 12,764 small cases. Deliberately deleting the conjugate changed 37,056 predictions out of 81,728 in its branch. Only 16 comparisons involved a square or $q$ times a square. The unconditional comparison is what makes the much larger test meaningful.

\newpage

# 4. Proof coverage and independent checks

**The sign condition.** The formal statement uses two signed odd integers, Euclidean floor division, the open interval and an explicit nonsquare test modulo $q$. Lean proves the conversion to the original restricted tests. The general exclusions now take arithmetic hypotheses on the reduced levels and internally build the prime lists. At an odd prime above five the two independent parity witnesses contradict either bit. At level 25 the two choices are also impossible. At 5 the bit must equal one.

At level 15 one witness eliminates **both** choices. Here $d=3$. Put $h=1,u=11$. The interval contains only 4 and 7 after removing nonunits. The floors change from $0,0$ to $2,5$. Their sum changes parity although $d\nmid h$. This removes the need for two separate polynomial expansions in the manuscript. Independently testing all 1,108,176 admissible residue pairs for odd $5\le m\le201$ left only $(m,\epsilon)=(5,1)$.

**The sequence checks.** The recurrence with history, a matrix power with shorter history, and a homogeneous cyclotomic polynomial agreed on the entire surviving integer for all 66,740 cases from 710 parameter pairs at $3\le N\le96$. Literal trial factorization agreed in 3,672 small cases. Every one of the 59,640 cases at $N\ge13$ passed, including 25,704 with $C<0$. Another 45 selected tests used matrix powers, inclusion-exclusion and the shorter history through a maximum index of 510,510. This is a sparse sample. Separately, all $2^{20}$ subsets of the first twenty Fibonacci terms gave precisely the sixteen predicted squares.

**What still needs proof in Lean.** Construct the cyclotomic factors and real norm with the required identities in this setting. Assemble the local calculations and global reciprocity into (1), including the possible extra prime. Formalize the general descent in §3 and remaining cases, including pure powers of three and the connections from the explicit small-factor expressions back to $A_N$. Finally combine those results to inhabit `LucasTarget.Target`. This is the distinction between a formal proof of an equivalence, a formal proof of the reduced obstructions and a formal proof of the conjectured conclusion.

**Reproduction and provenance.** The [audit directory](https://github.com/iandoxsee/polygon-tilings/tree/main/working-notes/fibonacci/target-audit) links source, output, formal declarations and build commands. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematical arguments, formalization, testing and writing. These are internal checks, pending independent review.
