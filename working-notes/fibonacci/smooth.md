---
title: "Sixteen ways to make a square"
subtitle: "A Lean-checked Fibonacci theorem for indices supported on 2, 3 and 5"
author: "Ian Doxsee · Working note for independent review"
geometry: margin=0.87in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. What the theorem says

Choose as many distinct indices as you like from
$$
 1,2,3,4,5,6,8,9,10,12,15,16,18,20,24,25,27,30,\ldots
$$
These are the **5-smooth** positive integers $2^a3^b5^c$, with unrestricted nonnegative exponents. Multiply the corresponding Fibonacci numbers, starting with $F_1=F_2=1$. When is the result a square?

**Answer.** Choose any combination of the four blocks
$$
 \{1\},\qquad \{2\},\qquad \{3,6\},\qquad \{12\}.
$$
These give $2^4=16$ distinct index sets, including the empty choice. The products can coincide. Indeed $F_3F_6=2\cdot 8=4^2$ and $F_{12}=144=12^2$. The count stays at sixteen in **every finite pool** of 5-smooth indices containing the four blocks.

**Why no other choices?** Call a prime a witness at $n$ if it divides $F_n$ to an odd exponent, divides no earlier positive term and does not divide the discriminant 5. We prove the following stronger statement.

**Theorem.** At every 5-smooth index $n>2$ there is a witness if and only if
$$
 n\notin\{5,6,12\}.
$$
At 5 the prime 5 itself is new, so it still works for the product question. At 6 and 12 the primes involved have already appeared at 3 or 4. To see the product claim, take the largest chosen index outside the four blocks. Its new prime has odd exponent. Earlier indices cannot alter that exponent. Later indices in the blocks can only contribute a square or a power of 2, and 2 first appeared at 3. Thus the exponent stays odd.

For example, a product using index 15 and any earlier indices fails because $F_{15}=610=2\cdot5\cdot61$ and 61 is new. The proof below lets the indices grow without ever factoring those large Fibonacci numbers.

**Scope.** The Lean theorem uses no conjectural input about unrestricted indices. It is a separate, elementary proof for this family. The much broader Fibonacci manuscript remains under review. We make no priority claim.

\newpage

# 2. How to shrink the index

Write $n=rL$ with every prime factor of $r$ dividing $L$. Let $V_r=F_{r-1}+F_{r+1}$ be the Lucas number. Put $x=V_r$ and $C=(-1)^{r+1}$. Sampling the Fibonacci recurrence gives
$$
 F_{rj}=F_r U_j,\qquad U_0=0,\quad U_1=1,\quad U_{j+2}=xU_{j+1}+C U_j,
 \qquad x^2+4C=5F_r^2.
$$
For instance at $n=45$ take $r=3,L=15$. The new parameters are $x=4,C=1$.

A witness for the sampled sequence at $L$ transfers to $n$. It avoids $5F_r^2$, so the exponent is unchanged. Its first Fibonacci index $k$ divides $rL$ by the gcd identity. The first sampled hit has index $k/\gcd(k,r)=L$. Each prime of $r$ divides $L$, forcing the entire exponent from $r$ back into $k$ and giving $k=rL$. In the reverse direction **any** step $r$ works when $L>1$. An original witness cannot divide $F_r$ and would have been detected earlier if a smaller sampled index worked.

## Which factor needs checking?

Use $U_L=B A$ with $A$ as below. At odd $L$ the sign is positive in all cases. The choice of $L$ is specified on the next page.

| $L$ | Factor $A$ |
|---|---|
| 2 | $x$ |
| 3 | $x^2+1$ |
| 5 | $x^4+3x^2+1$ |
| 6 | $x^2+3C$ |
| 10 | $x^4+5Cx^2+5$ |
| 15 | $x^8+9x^6+26x^4+24x^2+1$ |
| 30 | $x^8+7Cx^6+14x^4+8Cx^2+1$ |

Here $A$ is the homogeneous cyclotomic factor evaluated at the two characteristic roots. All $U_d$ with $d$ a proper divisor of $L$ divide $B$, by the factorization into cyclotomic factors. A prime of $A$ outside $L$ cannot divide the discriminant or $B$. Indeed away from the characteristic dividing $L$, the roots of the cyclotomic polynomial have exact order $L$. The ratio of our roots is defined since $C=\pm1$. In particular the roots cannot coincide. The Lean files check the required coprimalities by explicit polynomial identities.

Thus a prime of odd exponent in $A$ outside $L$ suffices. To find one, it is enough to rule out squares after allowing the primes dividing $L$. For example if only 3 can interfere, rule out $A=y^2$ and $A=3y^2$.

\newpage

# 3. The case checks

**Powers of two and their triples.** For $n=2^a$, $a\ge2$, take $L=2$. The traces at steps $2,4,8,\ldots$ start at 3 and iterate $x\mapsto x^2-2$, staying 3 modulo 4. For $n=2^a\cdot3$, $a\ge3$, take $L=6$. The same traces from step 4 onward avoid 0 modulo 3. Now $A=x^2-3$ is 6 modulo 8, neither a square nor twice a square. At $n=3$ use 2 directly.

**Higher powers of three.** For $n=2^a3^b$, $b\ge2$, use 3 if $n$ is odd and 6 otherwise. The trace starts at $V_3=4$ and tripling at odd steps gives $x\mapsto x(x^2+3)$, preserving evenness and residue 1 modulo 3. Further doublings preserve evenness and the lower bound 4. At 3 the factor $x^2+1$ avoids 3 and is between squares. At 6 the odd factor $x^2\pm3$ lies strictly between consecutive squares. For the plus sign the trace is 1 modulo 3. For the minus sign $x^2-3=3y^2$ is impossible modulo 9.

**Powers of five with any number of twos.** For odd $n=5^c$, $c\ge2$, take $L=5$. The factor lies strictly between $(x^2+1)^2$ and $(x^2+2)^2$. To rule out five times a square, iterate the trace map $x\mapsto x^5+5x^3+5x$ from $V_5=11$. Modulo 131 its orbit is
$$
 11\longrightarrow81\longrightarrow120\longrightarrow50\longrightarrow11.
$$
Then $A$ is 71 or 24, neither five times a square modulo 131. For even $n=2^a5^c$ with $a,c\ge1$ take $L=10$. At 10 use 11 directly. Otherwise $x\ge3$ and $5\nmid x$ by the discriminant identity. The odd factor avoids 5. For $C=1$ it lies between the squares of $x^2+2,x^2+3$, and for $C=-1$ between those of $x^2-3,x^2-2$.

**Both 3 and 5.** Use $L=15$ at odd indices and $L=30$ at even ones. Each factor is odd and avoids 3 and 5 by direct reduction, using $x^2\equiv1\bmod5$ at 15. For $C=1$, the equation $x^2+4=5F_r^2$ forces $x^2=1$ or 2 modulo 7. Substitution makes $A$ a nonsquare in both rows. For $C=-1$ we have $L=30$ and $x\ge3$. Put $t=2x^4-7x^2+1>0$. Direct expansion gives
$$
 4A-t^2=3(x^4-6x^2+1)>0,\qquad (t+1)^2-4A=x^4+4x^2>0.
$$
This completes the cases.

**Verification.** In the Lean package, start with `FibSmooth.lean`. Its classification, factorization, sampling and product results use the six companion files whose names start with `Fib`. The unrestricted product result in `FibProducts.lean` explicitly assumes the missing general theorem from index 13 on. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, Lean proofs, tests and writing.
