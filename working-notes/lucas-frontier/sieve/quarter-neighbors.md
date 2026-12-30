# Four and eight crossings per block

**Proof draft for independent review.** Let $p>20000$ and $q=cp+e$ be primes with $c>0$, $e=\pm1$ and $c\equiv2\pmod4$. Assume $p\le104976$ or $(p-1)/t_p\ge4$ for the [signature period](sparse-steps.md#2-the-period-from-a-single-prime). No signature test at $q$ is required. The case $3\mid c$ is the addition to [the three-step test](aligned-neighbors.md).

For coprime nonzero integers $P,Q$ with $Q\equiv2\pmod4$ let $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$. Under these hypotheses there is a prime outside $P^2-4Q$ dividing $U$ for the first time at $2^a p^b q^d$ with odd valuation, for every $a\ge0$, $b,d\ge1$. Here first means no earlier positive term is divisible by that prime. The conclusion depends on the linked proof drafts and a finite calculation.

Four crossings suffice unless the cutoff is very near one quarter of the circle. At eight crossings an entire block of odd positions contributes the overlap of a quarter sign with its own translate. This overlap is invariant under inverting the multiplier. Only two positions can be missing or added, and the remaining sums admit a finite check.

![Pairing odd positions leaves a quarter test.](quarter-neighbors.svg)

## 1. The four-step test

Suppose a witness is absent. Use the preliminary cases of [the three-step test](aligned-neighbors.md). Its odd old valuation is impossible since $4p$ divides neither $q-1$ nor $q+1$. Let $K$ be the folded prefix length at $pq$, $0\le K\le(pq-1)/2$, and
$$
 h=(p-1)/2,\quad J=\lfloor K/q\rfloor,\quad t=K\bmod p .
$$
The smaller-prime projection vanishes by [six symmetries and its finite check](six-symmetries.md), since the other step is $\pm1$. Thus $t=J$ or $p-1-J$. Let $W$ on nonzero residues be the binary difference of the prefix through $t$ and that through $J$ for $e=1$ or $p-1-J$ for $e=-1$. It is zero or the even function $[J<y<p-J]$.

Use $b=4,8$ as a slope parameter independently of the exponents. Put $n_b=\lfloor bK/q\rfloor$ and $\lambda=(1-e)/2$. Apply the crossing count of [§§1–2](aligned-neighbors.md#1-which-endpoint-at-p) with $jq+b$, now taking odd $j$. The base floors sum to zero by the lower sine test at $p$. Set $v=-1/j$, $u=v-e/b$ modulo $p$. Up to constants independent of the multiplier, the sum is
$$
 H_b(v)+\sum_{1\le a\le n_b,\ p\nmid a}G_{b,s}(ua),
 \qquad H_b(v)=\sum_{1\le a\le n_b,\ p\nmid a}W(va),\quad s=a\bmod b. \tag{1}
$$
It is constant for $v\ne0,e/b$. Here $G_{b,0}=0$ and, writing residues least nonnegatively,
$$
 G_{b,s}(z)=[1\le(z+es/b+\lambda\bmod p)\le C_s],
 \qquad C_s=(\lfloor sq/b\rfloor+\lambda)\bmod p .
$$
Indeed for $a=bi+s$, the lower endpoint of the crossing contributes the prefix through $ei+\lfloor sq/b\rfloor$ modulo $p$. Deleting the multiples of $q$ and using the adjusted orientation leaves the difference from the prefix through $i$ or $p-1-i$ respectively. Wrapping an endpoint costs only a constant. For $s=0$ a possible discrepancy at $va=-i$ for $e=-1$ would require $v=e/b$.

The changes between $z$ and $z+1$ of $G_{b,s}$ occur at
$$
             -\frac{es\bmod b}{b},\qquad -\frac{qs\bmod b}{b}
                           \pmod p,                                      \tag{2}
$$
with equal changes cancelling. This follows by taking the two ends of its defining interval. Write $B(z)=[p/4<(z\bmod p)<3p/4]$. For $b=4$ the two residues in the numerators coincide for even $s$, and for odd $s$ they are 1 and 3. These are exactly the two changes of $B$, after multiplication by $-1/4$. Hence
$$
                  H_4(v)+\sum_{a\le n_4,\ a\text{ odd}}B(ua)
$$
is constant on the indicated domain, using positive indices. Both functions are even in their own arguments, so the [two-center argument](aligned-neighbors.md#2-a-middle-third-sum) makes the second constant for all nonzero $u$.

On opposite pairs $B(x)$ is the sine signature of $p+2$ at $2x$ by the double-angle identity. The floor cocycle therefore gives
$$
      B(gx)+B(x)=s_g(4x)+s_g(2x)
$$
for an odd primitive root $g$ and its sine signature $s_g$. Apply [the boundary rotation lemma](boundary-rotation.md) with step two to the odd list through $n_4$. We obtain
$$
      n_4=0,\quad p-2\le n_4\le p+1,\quad\text{or}\quad n_4=2p-1.         \tag{3}
$$

## 2. What one full block contributes

In the middle case put $\delta=n_8-2p$, so $-4\le\delta\le3$. In (1) at $b=8$ the even $a$ give the second sum of (1) at $b=4$ with multiplier $2u$, constant by §1. We compute the contribution of all odd $a$ between 1 and $2p$, omitting $p$. Pair $a<p$ with $2p-a$. Put $s=a\bmod8$ and $z=ua$.

By (2) the changes of the pair are $-r/8$ at the following four numerators modulo eight:
$$
               es,\quad qs,\quad es-2ep,\quad qs-2qp .
$$
The reflection uses that a change at $z$ becomes one at $-1-z$. If $cs=-2e\bmod8$ the two pairs cancel. Otherwise all four odd residues occur. Indeed $qs-es=cps$ is $2ep$ or $-2ep$ modulo eight and $2qp\equiv2ep+4\bmod8$. In the second case these are exactly the four changes of $B(2z)$, whose boundaries are the odd eighths. Thus only one class of $a$ modulo four survives, contributing $B(2ua)$ up to a constant.

Write $a=p-2j$, $1\le j\le h$. The surviving $j$ have fixed parity. If even, $j=2x$ gives $1\le x\le p/4$. If odd, $j=p-2x$ gives $p/4<x<p/2$. These are complementary lists on opposite pairs, so in either case the contribution up to a constant is
$$
                C(8u),\qquad C(w)=\sum_{x=1}^h B(x)B(wx).
$$
It satisfies $C(w)=C(w^{-1})$, and is nonconstant. Indeed constancy would by the same floor cocycle give the hypothesis of [the boundary rotation lemma](boundary-rotation.md) on the odd list through $h$, since this list is the image under multiplication by $-2$ of the support of $B$. This length is excluded by the lemma.

When $\delta=-1,0$, the odd list is complete and $H_8$ is constant by complete periods. Thus $C(8u)$ is constant except possibly at $8u=-e$. Evenness removes that exception, a contradiction. For the other six values of $\delta$, the [finite comparison](quarter-sieve.md) excludes (1) directly for both possible choices of $W$. In its notation $z=eq\bmod8$ is 3 or 7 since $c\equiv2\bmod4$.

## 3. The two ends

In the first or last case of (3), $J=0$ or $h$ respectively. Pass to the [short list](aligned-neighbors.md#4-closing-the-argument) unless already at a terminal cutoff. Its open bound is at most $K+1$ in the first case and equal to $pq-1-2K$ in the last. Call this bound $L$. Then $H=\lfloor q/L\rfloor\ge2$. As in that proof, [the common-remainder argument](unbounded.md#2-the-sine-tests-locate-the-prime) yields a remainder of absolute value one, necessarily $e$, and quotient $c$. For $2\le H<666$ that quotient is divisible by every integer in $(H,2H]$, including a multiple of four. For $H\ge666$ it is divisible by every 165-smooth integer up to $H/4$, including four. Both contradict $c\equiv2\bmod4$. The terminal cutoffs are already [excluded](comparable.md#2-three-multipliers).

The [direct checks](audit_quarter_neighbors.py) compare 132,804 sums at each slope and 896 full odd blocks with their reduced expressions, including examples in which $q$ is composite. These computations illustrate the identities. Only the separate finite comparison and earlier results enter the proof. The arithmetic inputs and this proof have no end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively.
