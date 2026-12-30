# A gap between any two surviving sign cutoffs

**Proof draft for review.** Measure the distance between two angles by the number of embeddings whose signs change. At every odd conductor with at least two distinct prime divisors, allowing arbitrary repeated factors, we get a growing minimum distance between two survivors of a single sign test.

The key is to use **all nonzero multipliers**, including the nonunits. Subtracting two rows removes the entire unknown contribution of a returning prime. The resulting test has an additive Fourier transform. Its rational functions have too few zeros for a short cancellation.

![A spacing bound eliminates neighbors of a surviving cell.](spacing.svg)

## 1. The test and the gap

Write $N=Mq^e$ with $q$ the largest prime factor of the odd integer $N$, $e=v_q(N)$, $M>1$. Take
$$
 J=\{1\le j<N/2:\gcd(j,N)=1\},\quad d=|J|,\qquad
 W(x)=\min(x\bmod N,(-x)\bmod N)\bmod2.
$$
For $I\subseteq J$ put $F_I(a)=\sum_{j\in I}W(aj)$ over the binary field. Record
$$
         B(I)=\big(F_I(a)+F_I(a+M)\big)_{1\le a<N-M}.
$$
Thus $B(I)=0$ says that on **nonzero** residues $F_I$ depends only on $a\bmod M$. No equation at zero is assumed. The full set has vector zero as shown below.

**Spacing theorem.** If $B(I)=B(I')$ and their symmetric difference has size $k>0$, then
$$
                  N\le k!\left(\frac{2q}{q-1}\right)^k. \tag{1}
$$
The same bound holds with $k$ replaced by $d-k$ when positive. Put
$$
 r=\max\{s\ge0:s!(2q/(q-1))^s<N\}.
$$
Record a prefix by its number of retained positions, identifying 0 and $d$. Two distinct prefixes with the same vector have circular distance at least $r+1$. Every target vector therefore has at most $\lfloor d/(r+1)\rfloor$ candidates. The full-set bound ensures $d>r$. Since $q\ge5$, we have $r\sim\log N/\log\log N$ by Stirling's formula. Thus at most $O(\log\log N/\log N)$ of the cells survive a specified target. This counts cells, not angular length or density among recurrences.

## 2. Why short cancellations are impossible

By linearity take $I'=\varnothing$. Work over an algebraic closure of $\mathbb F_2$ with a primitive $N$th root $\zeta$. The roots are distinct since $N$ is odd. The identity
$$
             W(x)+W(x-1)=1+[x=1/2\bmod N]
$$
follows by walking along the least absolute residues. For $Z^N=1$, $Z\ne1$, multiplying by $Z^x$ and summing gives
$$
   \sum_{x\bmod N}W(x) Z^x=\frac{Z^{1/2}}{1+Z}.
$$
Here $1/2$ in a root exponent is the inverse of two modulo $N$. Write $s_j=(2j)^{-1}\bmod N$. Since $B(I)=0$, the function $F_I$ agrees with a function of period $M$ except possibly at zero. The transform of a periodic function is supported on multiples of $q^e$. A change at zero adds a constant $C$. Substituting $x=aj$ therefore gives
$$
       \sum_{j\in I}\frac{1}{\zeta^{s_j v}+\zeta^{-s_j v}}=C
                \qquad(q^e\nmid v). \tag{2}
$$

Suppose (1) fails. In $\mathbb Z^k$ take the lattice of vectors congruent modulo $N$ to a multiple of $(s_j)_{j\in I}$. Its determinant is $N^{k-1}$ since this vector has order $N$. The open ball $\sum|x_j|<N(1-1/q)/2$ has volume
$$
                 \frac{(N(1-1/q))^k}{k!}>2^k N^{k-1}.
$$
By Minkowski's convex body theorem choose a nonzero vector in it with entries congruent to $t s_j\bmod N$. Thus $N\nmid t$. Put $g=\gcd(t,N)$ and $D=N/g$, and write the entries as $g b_j$. No $b_j$ is zero since every $s_j$ is a unit. We have
$$
                2\sum |b_j| < D(1-1/q). \tag{3}
$$

The multiplier $t$ may be a nonunit, so some of the $|b_j|$ may coincide. To separate those terms, allow an offset $c$. Substitute $v=c+tu$ and $X=\zeta^{gu}$ in (2). As $0\le u<D$ varies, $X$ runs over the $D$th roots exactly once. If $q^e\nmid t$, at most $D/q$ choices violate $q^e\nmid v$, for **every** $c$, since $t$ has additive order at least $q$ modulo $q^e$. If $q^e\mid t$, use every $c$ with $q^e\nmid c$, and no choices violate it.

Write $l_j=|b_j|$ and $a_j=\operatorname{sgn}(b_j)s_j$. For each allowed $c$ we obtain
$$
           \sum_{j\in I}\frac{\zeta^{c a_j}X^{l_j}}
                      {1+\zeta^{2c a_j} X^{2l_j}}=C.
$$
The denominators are nonzero at the retained roots by (2). After clearing them, the degree is at most $2\sum l_j$, strictly smaller than the number of retained roots by (3). Thus this is an identity of rational functions. At zero we get $C=0$. Comparing the coefficient at the smallest $l_j$ gives
$$
                      \sum_{j:l_j=\min l_i}\zeta^{c a_j}=0.
$$

The labels in this last sum are distinct units since $J$ uses one choice per opposite pair. Their indicator has Fourier transform zero outside the multiples of $q^e$, even in the case where we restricted $c$. Fourier inversion forces it to be periodic modulo $M$. But every class modulo $M$ contains a multiple of $q$, by coprimality. A nonempty set of units cannot have such an indicator. This proves (1).

## 3. From a missing Lucas witness to a target vector

Use coprime nonzero integers $P,Q$ with distinct characteristic roots of nontorsion ratio. Write $U_0=0$, $U_1=1$, $U_{i+2}=PU_{i+1}-QU_i$. At $n=N,2N$ respectively, put $s=1,-1$ and
$$
 z=s(P^2/Q-2),\quad \eta_j=2\cos(2\pi j/N),\qquad I_z=\{j\in J:\eta_j>z\}.
$$
If there is no prime outside $P^2-4Q$ first dividing at $n$ to odd order, then
$$
 \begin{array}{ll}
 B(I_z)=0 & (P\ {\rm even}\ \text{or}\ 4\mid Q),\\
 B(I_z)=B(I_{-c}) & (PQ\ {\rm odd},\quad c=\pm1,\quad c\equiv sQ\bmod4).
 \end{array} \tag{4}
$$
For $Q\equiv2\bmod4$ there is also at most one **target vector** for each $N$, although it need not be zero. Compare any two failures directly as below.

Work in $\mathbb Q(\zeta_N)^+$ with $Z=P^2-2Q-sQ\eta_1$. As in [the norm proof](firststrip.md#1-why-the-local-equations-hold), the norm is the homogeneous cyclotomic factor at $n$. The same proof works with repetitions. At a divisor of the norm the reduced root ratio has order $n$ stripped of the residue characteristic, by the cyclotomic polynomial identity in that characteristic. A prime of $N$ smaller than $q$ cannot contribute since the order would be divisible by $q$ and divide the smaller prime plus or minus one. Two is impossible since the odd part of the order is $N>3$. A prime away from $n$ must be new and outside the discriminant, and its valuation in $U_n$ is its valuation in the norm by cyclotomic factorization. The linear expression in $\eta_1$ identifies the unique degree-one prime there since the coefficient is a unit at norm divisors and $\eta_1$ generates the integer ring. Thus all valuations at odd places are even except possibly above $q$.

In the first row $Z$ is a signed square modulo four since $2+\eta_1=\eta_{1/2}^2$ and $2-\eta_1\equiv-(2+\eta_1)\bmod4$. In the second divide by $1+c\eta_1$, giving $-1\bmod4$. The divisor is a unit outside $q$. For the plus sign use $(1-\zeta_N^3)/(1-\zeta_N)$ up to a root of unity. The numerator can be a nonunit only at $N=3q^e$ in this setting. For the minus sign use $(1+\zeta_N^3)/(1+\zeta_N)$ up to sign and a root of unity. In the twice-odd case any two such $Z$ are congruent to $1+2\eta_1$ modulo four, so their quotient is one modulo four at two.

After a possible sign adjustment pair the resulting element by Hilbert reciprocity with $\eta_{a/2}/\eta_{(a+M)/2}$ for $1\le a<N-M$. The two traces are units since their roots have nontrivial odd order. They agree on reduction at every place above $q$ since $\zeta_N$ reduces to order $M$. This kills the returning-prime contribution. Other odd places contribute trivially by even valuation. The dyadic contribution vanishes by the adjustment to a square modulo four, giving an unramified or split quadratic algebra.

At infinity the negative-sign bit of $\eta_{a/2}$ is $W(aj)$. Every such trace has positive norm. If $L=N/\gcd(a,N)$ omits a prime factor of $N$, the relative degree to that real field is even. Otherwise inclusion-exclusion gives even parity for the number of odd unit positions at order $L$. In detail this parity is
$$
 \sum_{b\mid L}\mu(b)\frac{(L/b)^2-1}{8}\bmod2,
$$
by counting the odd integers below $(L/b)/2$ modulo two. The function $(v^2-1)/8\bmod2$ is additive on odd products, so the sum vanishes for at least two distinct prime factors. Consequently complementation of a prefix changes nothing. The archimedean pairing is exactly (4), or equality of the two vectors for the twice-odd comparison.

## 4. Testing complete coverage

**Conjecture.** For every $N$ as above, the $d$ prefixes of lengths $0,\ldots,d-1$ have distinct vectors. This would reduce each target to at most one cell after identifying the two extremes. A cell means the entire interval of parameters with the same prefix. For example, (4) would force the prefix at $z$ to match that at $-c$ for odd coefficients. For even $P$ or $4\mid Q$ only the two extremes would remain. This would still leave the [global square problem](local-limits.md) in those cells.

The [finite verifier](cover.cpp) confirms injectivity for all 5,701 eligible odd $N\le15001$, including repeated factors. There are 16,570,236 cells after identification, representing 32,941,955,070 unordered pairs within conductors. The program partitions by up to 64 further rows at a time. It stops once every class is a singleton. The comparisons use exact bit strings and previous partition labels, without hashing. Compile and run with

~~~sh
g++ -O3 -std=c++17 cover.cpp -o cover
./cover 15001
~~~

For powers of two in the index beyond $2N$, one may use [sampling](index-reduction.md#what-changes-under-sampling) and apply the sign test to the changed coefficients. The unbounded result here is spacing. The exact one-cell statement is finite. No assertion about the number of actual square values follows from counting the cells alone.


## 5. When the sieve leaves no cells

For $Q\equiv2\bmod4$ we can compute the target directly. Allow repeated prime factors. Put
$$
 D(a)=\sum_{h\mid N,\ h>1,\ (h,a)=1,\ N/h\text{ squarefree}}|a^{-1}|_h\bmod2,
$$
using the inverse and the magnitude of the least residue separately modulo each $h$. Then failure requires
$$
                   B(I_z)_a=D(a)+D(a+M).
$$
For every odd $21\le N\le15001$ with at least two distinct prime factors this target is **absent**. Consequently there is a witness at both $N$ and $2N$ for every admissible pair in this coefficient class, with either sign of the discriminant. For squarefree conductors this gives a separate finite route to part of the [earlier squarefree result](squarefree-complete.md) and the real-root theorem cited there. The same calculation also covers 1,373 nonsquarefree conductors.

Here are details of the dyadic correction. Use the [local formula](one-unit.md) with digit $L(v)=(\sigma_2 v-v^2)/(2v^2)\bmod2$, where $\sigma_2$ doubles the subscripts. This is additive on products of local units. Since $Z\equiv1+2\eta_1\bmod4$, its digit is $\eta_2$ modulo two. The digit of $\eta_{a/2}$ is $1/\eta_a$ by squaring the trace. Thus the total dyadic bit against that unit is the reduction of the real-field trace of $\eta_2/\eta_a$.

Write $\xi$ for a primitive $N$th root in characteristic two. Unfold the real trace over opposite pairs and use the transform in §2 at $\xi^{2ia}$ to obtain
$$
 \sum_{i\bmod N,\ (i,N)=1}\frac{\xi^{2i}}{\xi^{ia}+\xi^{-ia}}
 =\sum_{x\bmod N}W(x)\sum_{(i,N)=1}\xi^{2i(1+ax)}.
$$
By inclusion-exclusion, the inner Ramanujan sum is
$$
        \sum_{h\mid N,\ h\mid 1+ax} h\,\mu(N/h).
$$
Indeed restricting $i$ to multiples of $N/h$ gives a geometric series of length $h$. Since $N$ is odd, each $h$ with $N/h$ squarefree contributes exactly when $1+ax\equiv0\bmod h$. Thus we require $(a,h)=1$ and sum over $x\equiv-1/a\bmod h$. For a least signed representative $r$ of this class, the least representatives of the lifts are $r+th$ with $|t|\le(N/h-1)/2$. Their parities sum to $r\bmod2$ by symmetry. This proves the formula, including the zero contribution for $h=1$. The condition on $N/h$ matters for repeated factors.

![At N=35 the last two cells disappear in the fourth comparison.](dyadic-target.svg)

For example $N=35$ gives $M=5$. In increasing order the embeddings have labels $1,2,3,4,6,8,9,11,12,13,16,17$. Starting with the twelve possible prefix lengths after identifying the full and empty sets, the multiplier pairs $(11,16),(22,27),(3,8),(14,19)$ leave respectively six, four, two and zero cells. At $N=15$ the target instead matches the prefix of length one. This is the cell containing $P=1,Q=2$ at index 30, a genuine failure.

The [target verifier](dyadic-target.cpp) uses the extended Euclidean algorithm for each inverse and returns zero for a nonunit. Each row removes every prefix with the wrong bit. The 5,700 conductors have 16,570,232 cells after identification of the two extremes. At most 26 rows per conductor in the chosen order suffice for this finite range. A separate [polynomial check](audit_spacing.py) works directly in characteristic two at small conductors and includes a known surviving example at index 30.

~~~sh
g++ -O3 -std=c++17 dyadic-target.cpp -o target
./target 15001
python3 audit_spacing.py
~~~

A possible route beyond the finite computation is to force the inverse-residue vector to disagree with every prefix at some pair of multipliers congruent modulo $M$. This would be sufficient in this coefficient class. In the other classes (4) has a target which is itself a prefix vector. No proof of injectivity can remove that prefix.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, exposition and verification. This is a paper argument with finite computation, without end-to-end Lean certification.
