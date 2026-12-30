# Beyond comparable primes, up to the square of the smaller prime

**Proof draft for independent review.** Let $P,Q$ be nonzero coprime integers with $Q\equiv2\bmod4$. Put $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. Take odd primes
$$
  5\le p<q<p^2,\qquad q\not\equiv\pm1\bmod p .
$$
Assume that some power of two equals $-1$ modulo the odd part of $p-1$ (allow modulus one), or $p\ge7$ and $(p-1)/t_p\ge64$ for the [signature period](sparse-steps.md#2-the-period-from-a-single-prime). There is no signature condition at $q$.

**Claim.** For every $a,b\ge1$, $c\ge0$, a prime outside $P^2-4Q$ first divides the sequence at index $2^c p^a q^b$ and occurs there with odd valuation.

The [comparable-prime argument](comparable.md) leaves two short lists of possible cutoffs when $q<3p$. Here we let their lengths grow. A rational multiplier arranges that **all hits lie on a single line**. Changing its slope controls how many lattice points fit before a cutoff.

![For p = 11, q = 73 and K = 43, the multiplier −8/3 has five hits.](single-block.svg)

## 1. Reduction to two blocks

Use the preliminary cases and [§1 of the comparable-prime proof](comparable.md#1-two-consequences-of-a-missing-witness). The bound $q<3p$ first enters in §2 there. In particular $p\nmid q\pm1$ rules out an old prime of odd valuation. If a witness were missing, we would have $0\le K\le H=(pq-1)/2$ with two properties.

* Among opposite pairs of units modulo $pq$, the set represented by $1,\ldots,K$ has even overlap with every multiplicative translate.
* With $J=\lfloor K/q\rfloor$ and $t=K\bmod p$ we have $\min(t,p-1-t)=J$. The sum of squares comparison at $p$ gives $J=0$ or $(p-1)/2$.

In the first block $K<q$. In the last $H-K\le(q-1)/2$. We use $q<p^2$ only to bound how many multiples of $p$ fit in these lengths.

## 2. First block

If $0<K<q$ then $t=0$ or $p-1$, so $K=ip$ or $ip-1$ with $1\le i<p$ since $ip\le q<p^2$. Drop a final multiple of $p$ if present. Choose an integer $0<z<p/2$ and take
$$
                  u=(z-p)/z\bmod pq.
$$
A hit is a pair of signed units $x,y$ with absolute values at most $ip-1$ and $y\equiv ux\bmod pq$, up to simultaneous negation. Since $u\equiv1\bmod p$ and $u\not\equiv1\bmod q$, orient each hit uniquely by $x-y=ps>0$. Substitution gives $x\equiv zs\bmod q$, hence
$$
 x=zs+vq,\qquad y=-(p-z)s+vq.
$$
For $v>0$ we would have $x>q$ and for $v<0$ we would have $y<-q$. Both are impossible. Thus hits correspond exactly to
$$
  1\le s\le \left\lfloor\frac{ip-1}{p-z}\right\rfloor,\qquad p\nmid s.
$$
Indeed $z<p-z$, both coefficients are units, and $s<q$.

* For odd $i$, choose $z=1$. The floor equals $i$.
* For even $i\le p-3$, take $z=\lceil(p+1)/(i+1)\rceil$. This is below $p/2$ since $z\le\lceil(p+1)/3\rceil\le(p+3)/3$ for $p\ge7$, with $z=2$ at $p=5$. The floor is $i+1<p$. For the lower bound use the defining ceiling. For the upper bound use $z\le(p+i+1)/(i+1)<(2p+1)/(i+2)$, where the strict inequality follows from $(i+1)^2<ip$.
* For $i=p-1$, take $z=2$. The floor is $p+1$ and removing $s=p$ leaves $p$ hits.

Each count is odd. Thus only $K=0$ survives.

## 3. Last block

Here $t=(p-1)/2$, so $H-K=ip$ with $0\le2ip\le q-1$. Assume $i>0$, whence $i<p/2$. Complement and double as in [the last overlap](comparable.md#2-three-multipliers). Complementation preserves parity since the number of opposite pairs is even. The new representatives are odd units of absolute value at most $2ip-1$.

Use $u=(z-2p)/z$ with $z$ odd, $1\le z\le p-2$. Here $2p-z<q$ since $2ip<q$. Both representatives are odd, so orient by $x-y=2ps>0$. As above $x=zs,\ y=-(2p-z)s$. Count the odd $s$ through $(2ip-1)/(2p-z)$, all below $2i<p$.

For $i\equiv1,2\bmod4$ take $z=1$. The floor equals $i$, giving odd parity. Otherwise let $b$ be the first integer $1\bmod4$ above $i$, either $i+1$ or $i+2$. To count the odds through $b$ choose the least odd integer $z$ in
$$
 2p-(2ip-1)/b\le z< 2p-(2ip-1)/(b+2).
$$
This interval has length greater than two since $2ip-1>(i+2)(i+4)$ by $i\ge3$ and $p\ge2i+1$. Its left endpoint is positive and at most $p-2$ since $p(i-2)\ge2i+5$, except at $(p,i)=(7,3)$. Thus the chosen $z$ is allowed and gives an odd count.

For $(p,i)=(7,3)$ take the multiplier 5. Here $q\ge43$ and $5\cdot41+41<7q$, so the signed equality $y=5x$ holds as integers. Positive hits are $1,3,5$ only.

Thus $K=H$ in the last block. The endpoint arguments [at the end of the comparable-prime proof](comparable.md#2-three-multipliers) now give the claim. Those arguments use no upper bound on $q$.

**Scope and checks.** The overlap calculations apply also to $q\equiv\pm1\bmod p$ if the two block alternatives and even overlaps are known by other means. The smaller-prime sum of squares does not give those alternatives in these residues. The [finite audit](audit_single_block.py) checks 1,296 prime pairs with $5\le p\le43$, $p<q<p^2$, including these residues for the overlap checks. It counts directly in the original prefix and complement for 40,438 first-block and 9,781 last-block cutoffs. The arithmetic proof depends on linked drafts and has no end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
