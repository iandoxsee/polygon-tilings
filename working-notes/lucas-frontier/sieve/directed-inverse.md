# A hidden inversion in the directed counts

**Proof draft.** Let $p$ be an odd prime and $S=(A,B]$ an interval of integers, $0\le A\le B<p$. Put $w=B-A$ and $C=p-1-B$. Assume
$$
        N_S(t)=\#\{x<y:\ x,y\in S,\ y\equiv tx\pmod p\}
$$
has constant parity for all $t\in\mathbf F_p\setminus\{0,1\}$. The [directed gap argument](directed-gap.md) supplies this hypothesis in the two-prime returning case, taking $A=\min(J,T)$ and $B=\max(J,T)$ there.

**Claim.** Fix $0<\varepsilon<1/6$. For all sufficiently large $p$, either $w\le1$, or $A+C\le1$, or
$$
 w>p^{1-\varepsilon},\qquad \max(A,C)>p^{1-\varepsilon},
 \qquad \min(A,C)>p^{1/6-\varepsilon}
$$
for all remaining intervals. No order or signature hypothesis is used. The size of a positive margin means how many positions are omitted at that end. Section 4 excludes a zero margin exactly. The case of two large margins remains open.

The main idea is to swap the two pieces of the sum $y=ty+(1-t)y$ modulo $p$. This turns multiplication into an inversion after shifting by one. The same Kloosterman bound used in [the inverse-slope argument](reflection-bound.md#4-an-almost-constant-function-on-each-fiber) can then detect even a single visible jump.

![A paired argument changes the number of hits from three to two](directed-inverse.svg)

## 1. The new symmetry

For $x\ne0,1$ let
$$
            F(x)=\sum_{i=1}^A [ix\bmod p\in S]\pmod2 .
$$
Then
$$
             F(x)=F\left(\frac{x}{x-1}\right).                 \tag{1}
$$
Indeed put $t=1/x$. For each $y\in S$ the condition $ty\bmod p<y$ is unchanged under $t\mapsto1-t$. If $ty\bmod p$ lies strictly between 0 and $y$, the new residue completes it to $y$. Otherwise the two residues sum to $p+y$ and both exceed $y$. Among those below $y$, the ones in $S$ contribute to $N_S(x)$ and the rest to $F(x)$. Constant parity gives (1).

This test is effective even for small examples. At $p=101$, $S=(3,61]$, the arguments 16 and 28 are exchanged by (1), but $F(16)=1$, $F(28)=0$. Thus this interval cannot occur.

## 2. Both margins cannot be short

By reflection $x\mapsto p-x$ we may assume $C\ge A$, since this exchanges directed ratios with their inverses. For $t\ne0,1$ one has
$$
 N_S(t)\equiv\frac{p-1}{2}+A+C+N_{(0,A]}(1/t)+N_{(0,C]}(t)
                +\sum_{x=1}^A [tx\bmod p>p-1-C]\pmod2.
$$
Indeed the full permutation has exactly $(p-1)/2$ rising edges, by pairing opposite residues. Remove all rising edges starting in the first $A$ positions or ending in the last $C$. Their counts are $A-N_{(0,A]}(1/t)$ and $C-N_{(0,C]}(t)$ since a descending edge starting in the first interval stays in it and likewise one ending in the last. Add back the intersection.

For integers $t\ge2$ with $(t+1)C<p$, the last three terms together give $\lfloor C/t\rfloor$, since there is no wrap. If $2\le C$ and $C(C+2)<p$, take $t=C,C+1$. If $C(C+2)\ge p$ and $C\le p^{1-\varepsilon}$, take $t$ between $p^{\varepsilon/2}$ and $2p^{\varepsilon/2}$. For large $p$ the no-wrap condition holds and [reciprocal equidistribution](power-gap.md#reciprocal-phases) gives both floor parities. Indeed $C/p^{\varepsilon/2}$ grows to infinity and is bounded by a fixed power of $p^{\varepsilon/2}$. If $C=A=1$, only the last term varies, selecting $t=-1$. This proves the assertion about the maximum.

## 3. One positive short margin is impossible

Suppose $w\ge2$, $A+C\ge2$ and $1\le A\le p^{1/6-\varepsilon}$, orienting so that $A\le C$. Apply §2 and [the directed gap theorem](directed-gap.md) with exponent loss $\varepsilon$. Thus $B,C>p^{1-\varepsilon}$. At $x=B/A$ only the last of $x,2x,\ldots,Ax$ is about to leave $S$. Put
$$
                  L=\frac14\min\left(\frac{B}{A^2},\frac{C}{A}\right).
$$
On the integer intervals $I=(B/(2A),B/A]$ and $J=(B/A,B/A+L]$ the counts are $A$ and $A-1$ respectively. In fact $x>A$ there since $B>2A^2$, $(A-1)x\le B$, and $Ax<p$. The longer interval on the left is useful. We have $L\ge p^{1-\varepsilon}/(4A^2)$ and $B/(2A)>p^{1-\varepsilon}/(2A)$, so $|I||J|\gg p^{2-2\varepsilon}/A^3\ge p^{3/2+\varepsilon}$.

The involution in (1) is $1+1/(x-1)$. It must send some element of $I$ into $J$. To see this, count $u\in I-1$, $v\in J-1$ with $uv=1$ modulo $p$ by additive Fourier inversion. With Fourier coefficients normalized by $1/p$, the zero frequencies give $(p-1)|I||J|/p^2$. Every other pair of frequencies $a,b$ contributes its coefficient product times
$$
          \sum_{u\ne0}\exp(2\pi i(au+b/u)/p),
$$
of absolute value at most $2\sqrt p$ by [Weil's Kloosterman bound](https://doi.org/10.1073/pnas.34.5.204) or geometric summation if one frequency vanishes. Each interval has Fourier norm $O(\log p)$ by summing the geometric-series bound $O(1/|a|)$ over nonzero least absolute residues. The error $O(\sqrt p\log^2p)$ is smaller than the main term. This contradicts (1).

[DirectedInverse.lean](DirectedInverse.lean) checks the pointwise equivalence of the two residue inequalities under $t\mapsto1-t$. Run `python3 audit_directed_inverse.py` to check the identities on arbitrary intervals without assuming a Lucas failure. This does not verify the analytic estimates or formalize the theorem. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.

## 4. An interval touching the boundary

In fact the zero margin alternative is impossible when $w,A+C\ge2$. Here is an exact proof for every prime $p\ge5$.

Reflect if needed to start at 1. The identity of §2 with $A=0$ shows that the omitted interval, reflected to start at 1, also has constant directed parity. Keep the shorter of the two, writing it as $[1,k]$ with $2\le k\le h=(p-1)/2$. The constant must be zero, by counting $y\le k$ with $2y\bmod p<y$, of which there are none.

Put $L(t)=\sum_{j=1}^k\lfloor tj/p\rfloor$ modulo two. For $2\le t<p$, $L(t)-L(t-1)$ counts precisely the $j\le k$ with $tj\bmod p<j$, hence has parity $N_{[1,k]}(1/t)=0$. Thus $L$ vanishes throughout $1,\ldots,p-1$. At $p-1$ this gives $k(k-1)/2$ even, so $k\equiv0,1\bmod4$.

For $p\nmid t$ it follows by translation by $p$ that
$$
               L(t)=[k\text{ odd}]\lfloor t/p\rfloor\pmod2.
$$
Subtract $L(t)$ from $L(3t)$. With $J_t$ the middle-third indicator of [the dyadic argument](dyadic.md#the-interval-theorem), we obtain
$$
             \sum_{j=1}^k J_t(j)=[k\text{ odd}]J_t(1)\pmod2.
$$
For even $k<h$ the dyadic interval theorem contradicts this. At $k=h$ even, take an odd lift $t$ of a quadratic nonresidue. Then $L(t)=1$ by Gauss's lemma in floor form. Indeed replacing the residues $tj\bmod p$ by their absolute representatives permutes $1,\ldots,h$ and changes the parity of their sum once per negative sign. Since $t$ is odd the same parity change is $L(t)$. The product of the signed residues gives the Legendre symbol by Euler's criterion.

For odd $k\le\lfloor p/3\rfloor$, [lower-third detection](dyadic.md#lower-third) distinguishes lengths $1,k$. For larger odd $k$, compare $t=1$ and $t=(p+1)/2$. The full sum through $h$ is constant by permutation. Each index in the tail $k<j\le h$ changes from inside the middle third to outside, since the new residue is $j/2$ or $(p+j)/2$. The right side also changes, so $h-k$ is odd. Hence $p\equiv1\bmod4$.

Now let $d$ be the exact power of two dividing $k-1$, so $d\ge4$, and take $0<c<d$ with $cp\equiv-1\bmod d$. Then $c\equiv3\bmod4$. For $t=(cp+1)/d$ the perturbation $j/(dp)<1/d$ never changes the floor, so $L(t)$ counts the floors of $cj/d$ through $k$. The first $d$ floors sum to $(c-1)(d-1)/2+c$, even by $c\equiv3\bmod4$. Every complete block has the same parity because $d$ is even. There are an odd number of blocks and the one remaining floor equals $c(k-1)/d$, odd. This contradicts $L(t)=0$ and completes the exclusion.
