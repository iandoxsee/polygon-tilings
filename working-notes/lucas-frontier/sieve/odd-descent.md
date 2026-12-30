# An even Euclidean algorithm near the half endpoint

**Proof draft for independent review.** Use [the returning-prime assumptions](lower-overlap.md) with odd radical $m=pq$, $5\le p<q$ primes. In particular $Q\equiv2\bmod4$, the coefficients are coprime, the roots are nonreal, the index lies outside $m,2m,4m$, a witness is missing and the old valuation at $q$ is odd. In [odd-list notation](odd-triangle.md) put
$$
 X=m-2K-2,\quad J=\lfloor K/q\rfloor,\quad
 D=\min(K\bmod p,p-1-(K\bmod p)),\quad
 Y=p-2J-2,\quad Z=p-2D-2,\quad \alpha=Z/p.
$$

**Claim.** Fix $0<\varepsilon<1/4$ and $0<\delta<\varepsilon/4$. Suppose $X\le m^{1-\varepsilon}$. For all sufficiently large $m$ depending only on $\varepsilon,\delta$ there are integers $b,r$ with
$$
  1\le b\le m^\delta,\qquad 0<r<b,\qquad r\text{ odd},
  \qquad |bZ-rp|\le m^\delta Y.                         \tag{1}
$$
Thus the smaller endpoint is confined to short neighborhoods of fractions with odd numerator. In the coordinate $\alpha$ these intervals have total length $O(m^{2\delta-\varepsilon})$ since $Y/p\le X/m$. This is a length bound in a real parameter. It gives no distribution theorem for actual Lucas cutoffs. A fraction in (1) can still occur. A separate [complementary triangle](odd-triangle.md) rules out a neighborhood of $1/2$.

The useful symmetry is between numerator and denominator. Opposite parity makes an overlap vanish upstairs. The two lower counts must therefore agree. Away from (1), one can also fold the numerator modulo twice the denominator without changing the count. Repeating these two operations reduces it to zero.

![A swap and reflection descent on a pair of opposite parity](odd-descent.svg)

## 1. The finite implication

By the [two endpoint bounds](lower-overlap.md#4-a-uniform-consequence-at-both-ends), §§4–5, along any such sequence with $m\to\infty$ we have
$$
 X\ge q,\qquad p\ge m^\varepsilon,\qquad
 \min(\alpha,1-\alpha)>m^{-\eta}
$$
eventually for every fixed $\eta>0$. Indeed constant prefixes violate the character law, and the lower bound for the distance of $D$ from either endpoint can be used with arbitrarily small exponent loss. Also $1\le Y\le X/q$, by writing $K=Jq+i$ with $0\le i<q$.

Let $N=\lfloor m^\delta\rfloor$. Suppose (1) fails. Then $b\alpha$ has distance greater than $NY/p$ from every odd integer for $1\le b\le N$. This also holds for the closest odd integer at or beyond $b$ by the endpoint bound. We have $2N<p$ and $2NX<m$ for large $m$.

Consider $0\le a\le N$, $1\le b\le N$ of opposite parity and put
$$
 F(a,b)=\sum_{\substack{1\le y\le Y\\ y\ {\rm odd}}}
       [\,|k|_{2b}\le b\alpha\,]\pmod2,
 \qquad k\equiv(b-ay)p^{-1}\bmod 2b ,
$$
where the bars denote distance to the nearest multiple. There is no further coprimality filter since $Y<p$. Here $k$ is odd. As in [the odd triangle calculation](odd-triangle.md#1-the-exact-test), the actual lower mixed count tests $|k+ay/p|_{2b}\le b\alpha$. The distance bound makes the two tests identical.

For $a>0$ the [mixed identity](cross-gaps.md#1-replace-squares-by-mixed-terms), complementing both smaller prefixes and using their odd representatives, gives $F(a,b)=F(b,a)$. Indeed $a\not\equiv\pm b\bmod p$ and the top overlap vanishes. A hit would have $ax\equiv\pm bx'\bmod m$ with odd $x,x'\le X$. The size bound forces equality over the integers and parity forbids it.

Replacing $a>b$ by $|a-2b|$ preserves $F$ because $k$ stays the same up to sign modulo $2b$. This strictly decreases the larger entry. Swap as necessary. Opposite parity prevents ties, and the process ends at $(0,b')$ with $b'$ odd, where $|k|_{2b'}=b'$ and $F=0$. Therefore every $F(a,b)$ vanishes.

For any odd $u$, choose $a$ to represent $b-pu$ up to sign modulo $2b$ in $[0,b]$. It has the required parity and $k\equiv\pm uy\bmod 2b$ since $y$ is odd. We have proved
$$
           \#\{1\le y\le Y:y\text{ odd},\ |uy|_{2b}\le b\alpha\}
                   \equiv0\pmod2 \qquad(1\le b\le N).           \tag{2}
$$
This is an exact consequence, with no restriction on the size of $u$.

## 2. Forcing an odd count

Suppose there is an unbounded sequence violating (1). Pass to subsequences on which $\log Y/\log m$ and $\alpha$ have limits.

If $Y=m^{o(1)}$, use $b=N$. With $u=1$ every position hits, since $Y<b\alpha$. Now choose the first positive odd $u>b\alpha/Y$. Then $b\alpha<uY\le b\alpha+2Y<b$. If $Y\ge3$, $u(Y-2)\le b\alpha$ since $b\alpha>Y^2$ eventually. Exactly the final position changes, a contradiction.

Otherwise $Y\ge m^\gamma$ for some $\gamma>0$. Put $L=\lfloor m^{\min(\gamma,\delta)/2}\rfloor$ and use only odd $b\in[L,2L]$, $u=1$. Every full block of length $2b$ contributes evenly by pairing $y$ and $2b-y$, the midpoint being excluded. Write $Y=2bh+v$, $0<v<2b$.

If $\alpha$ tends to a positive limit, fix a smaller positive constant $c$. We can arrange $0<v/b<c$ with either parity of $h$. Indeed $Y/(4b)$ is equidistributed modulo one on this progression by the [reciprocal phase estimate](power-gap.md#reciprocal-phases), since $Y/L\to\infty$ and $Y$ is bounded by a fixed power of $L$. The residual count is then $(v+1)/2=(Y+1)/2-bh$. The two choices give different parities.

Finally suppose $\alpha\to0$. Choose $b$ with
$$
              1/2<v/b<1,\qquad 1<b\alpha\bmod4<3.
$$
The residual count is now the number of positive odd integers through $b\alpha$, which is odd. To justify the choice, $Y/(2b)$ and $b\alpha/4$ are jointly equidistributed modulo one. For a fixed nonzero frequency on the first coordinate, the reciprocal proof just cited applies with the extra linear phase from the second coordinate. Take at least two differencing steps there, so that this phase disappears identically, with shifts even to preserve the progression. For a pure nonzero frequency on the second coordinate use geometric summation, since $\alpha\to0$ and $L\alpha\to\infty$ by §1. Weyl's criterion proves the assertion. Each case contradicts (2).

## Checks and scope

[OddDescent.lean](OddDescent.lean) verifies termination and vanishing from swap, fold and the base value. The arithmetic identities and equidistribution remain paper arguments. The [audit](audit_odd_descent.py) tests the mixed count, the fold, and the choice of the numerator for both parities of the denominator. The prime hypothesis on $p$ guarantees that every positive entry of the descent is a unit. For a composite smaller modulus that step needs a replacement.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and verification.

Reproduce the five Lean checks in this batch with `bash verify_odd_descent.sh | diff - odd-descent-lean.txt`.
