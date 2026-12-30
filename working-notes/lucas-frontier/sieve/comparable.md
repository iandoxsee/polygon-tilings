# A single overlap for two comparable primes

**Proof draft for independent review.** Take nonzero coprime integers $P,Q$ with $Q\equiv2\bmod4$, and put $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$. Take odd primes
$$
             5\le p<q<3p,\qquad q\ne2p-1,\quad q\ne2p+1.
$$
Suppose **at the smaller prime** $p$ either a power of two is $-1$ modulo the odd part of $p-1$ (allow modulus one), or $p\ge7$ and $(p-1)/t_p\ge64$ for the [signature period](sparse-steps.md#2-the-period-from-a-single-prime).

**Claim.** For every $a,b\ge1,c\ge0$ there is a prime outside $P^2-4Q$ that divides $U_n$ to odd order and divides no earlier positive term, where
$$
                         n=2^c p^a q^b.
$$
There is no upper cutoff on $q$ or signature condition at $q$. The size comparison and two exclusions matter. The excluded values are precisely $q\equiv\pm1\bmod p$ in this range.

**Idea.** Projection to the smaller prime forces the endpoints onto a short list. Return to the whole group before counting overlaps. A multiplier equal to one at one prime, but different at the other, can send exactly one selected pair back into the list. That contradicts Hilbert reciprocity.

![At 11 and 29, a multiplier leaves one overlap.](comparable.svg)

## 1. Two consequences of a missing witness

Use [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) for real roots, the [squarefree proof](squarefree-complete.md) for $a=b=1,c\le1$ and the [stride-two result](four-complex.md) for $a=b=1,c=2$. Otherwise suppose no witness exists and put $m=pq$.

In the [norm calculation](separated-signs.md#1-just-one-possible-old-prime) the only possible old prime of odd valuation is $q$. It would require $p\mid q\pm1$ by the reduced order, which we excluded. Thus the norm $Z$ to the real field of conductor $m$ itself has all odd-place valuations even and is one modulo four. No hypothesis on the order of two was needed here. Pair $Z$ with each conjugate. The odd and dyadic symbols are trivial, so its sign vector has even overlap with every multiplicative translate on
$$
                       G=(\mathbb Z/m)^\times/\{\pm1\}.
$$
By the [folding calculation](vandermonde-rows.md#3-the-common-interval-and-the-last-step) this vector, up to rescaling and complementation, is the set
$$
             A_K=\{[x]\in G:1\le x\le K\},\qquad 0\le K\le H=(m-1)/2.
$$
Here the notation means the image of the units in that interval. Rescaling preserves all overlaps. Complementation preserves their parity since $|G|=(p-1)(q-1)/2$ is even. Consequently
$$
               \#\{[x]\in A_K:[u x]\in A_K\}\equiv0\bmod2
                    \qquad(u\in G). \tag{1}
$$

Now project to opposite pairs at $p$. Use only [equation (2) and its proof](cubic-collision.md#1-two-projections-and-a-common-cutoff) there, which require the smaller-prime hypothesis and absence of an odd old valuation. They do not use the cubic orbit. In brief, the quadratic extension or conductor-four projection makes the sum constant under the inversion condition. Alternatively the period argument forces constancy. The sine unit of odd signature weight makes this constant zero. For $p=5$ the inversion argument works directly with odd part one. Counting the full prefix and deleting multiples of $q$ gives
$$
       f_{\min(t,p-1-t)}(x)=f_J(x/q),\qquad
       t=K\bmod p,\quad J=\lfloor K/q\rfloor ,
$$
where $f_l$ selects the first $l$ opposite pairs at $p$. Both lengths are at most $(p-1)/2$. They agree by cardinality. Summing squares on the two sets shows
$$
            (q^2-1)J(J+1)(2J+1)=0\bmod p.
$$
Hence $J=0$ or $(p-1)/2$.

## 2. Three multipliers

If $J=0$ then $K<q$ and $t=0$ or $p-1$. Apart from $K=0$, the prefix therefore consists of the units through $p-1$ or $2p-1$, since a multiple of $p$ is irrelevant. The longer list requires $q>2p$.

* **Through $p-1$.** Take $u=1-p$. For $1\le x<p$, a hit requires a signed representative $y$ with $0<|y|<p$ and $y\equiv x\bmod p$. Thus $y=x$ or $x-p$. The first is impossible modulo $q$, and the second requires precisely $x=1\bmod q$. There is exactly one hit.
* **Through $2p-1$.** Take $u=1-q$, a unit by hypothesis. For a hit, $1\le x<2p$ and $0<|y|<2p$ with $y\equiv x\bmod q$. Thus $y=x$ or $x-q$, since $q>2p$. The first is impossible modulo $p$. The second requires $x\equiv1\bmod p$, giving $x=1$ or $p+1$. Only $p+1$ works since $2p+1<q<3p$. Its image $p+1-q$ is a unit. Again there is exactly one hit.

If $J=(p-1)/2$, then $t=(p-1)/2$. Consequently $H-K$ is a multiple of $p$ at most $(q-1)/2<3p/2$. Apart from $K=H$ this leaves just $H-K=p$, requiring $q>2p$.

* **Last $p$ positions omitted.** Complement and multiply by $-2$. The resulting set is represented by the positive odd integers below $2p$ other than $p$, since $m-2x$ runs through those odd positions before the unit restriction. Take $u=1-2p$. For a hit, $y$ must be odd with $|y|<2p$ and congruent to the positive odd $x$ modulo $p$. Hence $y=x$ or $x-2p$. The first is impossible modulo $q$ and the second again forces precisely $x=1$.

Each case contradicts (1). Thus $K=0$ or $H$. With no odd old valuation these are exactly the endpoints needed by [the two-prime argument](mixed_rigidity.md#4-testing-a-repeated-prime) for $c\le1$ and [the transposed quarter and inverse-slope argument](sampled-quarter.md#4-returning-to-the-sampled-sequence) for $c\ge2$. In the latter case an odd multiple of $m$ is excluded at conductor four, and an even multiple gives the midpoint symmetry. If just $p=5$ occurs once, the repeated part has totient $q-1>5$ by $q\ge7$, contradicting [the repeated-part bound](reflection-bound.md). This proves the claim subject to the linked drafts.

## 3. What Lean checks

In [SingleOverlap.lean](SingleOverlap.lean), **criterion** identifies all $x$ with $0<x<R$, $e\nmid x$, admitting a signed target $|y|<R$ under $1-d$ modulo $de$, for $R\le d$. The theorems **narrow** and **wide** give the exact singleton inputs in the three cases above. Use $(d,e,R)=(p,q,p),(q,p,2p),(2p,q,2p)$, respectively. In the last case both sides are odd, so the original congruence modulo $pq$ lifts to one modulo $2pq$. Lean uses a relaxed target, with no unit condition on $y$. In each case the surviving input and its actual target are eligible by the displayed calculations. The links to unit pairs, parity and Lucas sequences are on paper. From the [Lean project](../../lean/) run

~~~sh
lake build FirstPrimes.QuarterObstruction
lake env lean ../lucas-frontier/sieve/SingleOverlap.lean
~~~

The [direct checks](audit_comparable.py) count the actual overlaps, independently of the modular case splits. The full argument has no end-to-end Lean verification. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the reasoning and checks.
