# Two-prime separation from a single prime test

**Proof draft.** The vector in [the spacing problem](spacing.md) distinguishes **all** prefix cells for the following unbounded test at $N=pq$, with $p<q$ odd primes. Identify the full and empty prefixes. No test at $p$ is required.

Let $h=(q-1)/2$ and write $W_m(x)=|x|_m\bmod2$ for the parity of the least absolute residue magnitude modulo an odd integer $m$. Work over the binary field on the $h$ opposite pairs at $q$. Define
$$
 \delta=\dim\left\{Y:\sum_{x=1}^h Y(x)W_q(ax)
     \text{ is independent of } a\ne0\bmod q\right\}-1 .
$$
The subtraction allows the constant vectors. Thus $\delta$ is the deficiency from rank $h-1$ of the rows $W_q(ax)+W_q(x)$.

**Sufficient conditions.** Require
$$
 h>3(p-1),\qquad q>(p-1)^2,
$$
and either $\delta=0$ or, with $K=\delta+1$,
$$
                   q>16pK^3(K+1). \tag{1}
$$
The first two requirements can in particular be replaced by $q>p^2$ for $p\ge5$. A non-explicit alternative to the rank requirement, for sufficiently large $q$, is $\delta+1<c\sqrt q$ with some absolute $c>0$.

The conclusion is purely combinatorial. For the [Lucas targets](spacing.md#3-from-a-missing-lucas-witness-to-a-target-vector) this means that in each indicated coefficient class at most one cell survives, counting the two extreme cells as one. There is no claim that this cell is impossible or that the rank requirement always holds.

## 1. Projection leaves only reflected pairs

Suppose two prefixes give the same vector. Write $I$ for the integers in their gap $(A,B]$ prime to $pq$, where $0\le A<B\le(pq-1)/2$. By the definition of the vector,
$$
 F(a)=\sum_{j\in I}W_{pq}(aj)
$$
depends only on $a\bmod p$ for $a\not\equiv0\bmod pq$. At $a=pb$ we obtain the prime test on
$$
 Y(x)=\#\{j\in I:j\equiv x\text{ or }-x\pmod q\}\pmod2 .
$$
Thus $Y$ is constant if $\delta=0$. Section 3 proves the same conclusion with the weaker requirements.

For $1\le x\le h$, the possible positions in increasing order are
$$
      x,\ q-x,\ q+x,\ 2q-x,\ 2q+x,\ldots,\ (p-1)q/2+x .
$$
There are $p$ positions. Exactly one is removed by $p$, since before absolute values these are $x+iq$ with $i$ running through a complete residue system. For either cutoff $C=A,B$ the length $L_C(x)$ of the initial list through $C$, before removing that position, takes at most two adjacent values and changes at most once. Indeed the ranges of successive entries are disjoint, and each entry is monotone in $x$.

Partition $[1,h]$ at the two changes. Some piece contains at least $p$ consecutive integers. On that piece put $m=L_B-L_A$. The removed position runs through the entire list as $x$ runs through a period modulo $p$. If $0<m<p$, the parity left in the gap takes both values, an impossibility. Thus $m=0$ or $p$ there. Either gives zero parity, so $Y=0$ everywhere.

Suppose $m=p$ on this piece. Then $L_A=0$ and $L_B=p$ there. The only positions possibly omitted elsewhere are the first and last, both increasing functions of $x$. The first could be omitted only to the left of this piece and the last only to the right. Consequently each column lacks at most one entry before sieving. Since the full retained column and the gap have even parity, no retained entry can be missing. The gap is the full set.

Otherwise $m=0$ on the long piece. Everywhere the two lengths differ by at most two. Only a difference of two can contribute retained entries, which must then both survive. To have such a difference, both lengths must move in opposite directions from their common value $l$. Thus the contributing columns are an initial or final segment where the same two consecutive entries $l,l+1$ of the displayed list occur. Both must survive since only one could be deleted. These entries add to $lq$.

More explicitly, if $l$ is even the two entries are $lq/2\pm x$, and the columns are an initial segment. If $l$ is odd the two entries are $(lq\pm(q-2x))/2$, and the columns are a final segment. We have proved that any nonempty proper gap must consist of pairs
$$
           (lq\pm v)/2,\qquad 1\le l<p,
$$
where the distances $v$ are consecutive positive integers of a fixed parity starting at 1 or 2. In fact all $v<p$. One of the residues $\pm lq\bmod p$ has an integer representative in $1,\ldots,p-1$ of the prescribed parity. Reaching that representative would delete one member of its pair.

![Two equal residues up to sign cancel at the large prime but the original conductor separates them.](two-prime-separation.svg)

## 2. The original modulus separates the pairs

Write $V$ for the set of positive $v$ above. For $k=0,1$ and $-(p-1)/2\le s\le(p-1)/2$, take $u=kq+s$. Then
$$
 F(2u)=\sum_{v\in V}
 \big(W_p(ul+kv)+W_p(ul-kv)\big). \tag{2}
$$
Indeed $W_{pq}(z)$ is $z$ minus the nearest integer to $z/(pq)$ modulo two. In each pair the two $z$ terms have even sum. For the nearest integers the arguments are
$$
 \frac{ul\pm kv\pm sv/q}{p}.
$$
Since $|sv|/q<1/2$, the perturbation cannot cross a half-integer boundary for the odd denominator $p$. Converting back to $W_p$ adds another even pair sum.

At $k=0$ the right side vanishes, covering every nonzero residue of $u\bmod p$. At $k=1$ it therefore vanishes when $p\nmid u$, and when $p\mid u$ the two terms in every pair coincide. Thus
$$
        \sum_{v\in V}\big(W_p(y+v)+W_p(y-v)\big)=0
                    \qquad(y\bmod p)
$$
since $l$ is invertible and $s$ runs over all residues. Subtract the identity at $y-1$. As $W_p(t)+W_p(t-1)=1+[t=1/2\bmod p]$, the resulting equation says that every residue occurs evenly among $\pm V$. These residues are all distinct. Positive members lie below $p$ and two of them cannot sum to the odd number $p$ since they have the same parity. This contradiction proves separation.

## 3. Allowing deficiency

Here is the explicit argument for (1), adapting the [compression of a periodic filter](angle-lock.md#2-why-a-small-deficiency-forces-exact-agreement) to two independent endpoints. Extend $Y$ evenly and put $Y(0)=0$. At every nonidentity $q$th root $z$ in characteristic two its additive transform is
$$
 \widehat Y(z)=\sum_{C=A,B}\sum_{j=-C}^C [p\nmid j] z^j .
$$
The multiples of $q$ cancel in opposite pairs. Multiplying by $1+z^p$ leaves for each endpoint just the two lists $[-C,-C+p-1]$ and $[C+1,C+p]$, with the same weights, using binary addition even if they overlap.

Assume $Y$ nonconstant away from zero. All its dilates lie in the space of dimension $\delta+1$ in the definition. Modulo constant functions they therefore give a dependence among the first $K$ dilates. By taking the additive transform this gives a nonempty set $S\subseteq[1,K]$ with
$$
              \sum_{i\in S}\widehat Y(z^i)=c
$$
for a constant bit $c$ at all nonidentity roots. Indeed the constant one extended by zero at zero has transform one there.

Choose $1\le b\le(4K)^2$ such that both $bA,bB$ are within $q/(4K)$ of multiples of $q$, by putting $(4K)^2+1$ successive multiples of the pair in a square grid of side $4K$. At $z^b$ replace these endpoint exponents by those small representatives. We obtain $\widehat Y(z^b)=R(z)$ with
$$
 R(X)=L(X)/(1+X^{bp}),\qquad
 \operatorname{supp}L\subseteq[-q/(4K),bp+q/(4K)].
$$
It cannot be a constant rational function since Fourier inversion would then make $Y$ constant off zero. The Laurent expansion at infinity shows $\sum_{i\in S}R(X^i)+c$ is nonzero. After omitting the constant term, the highest power comes uniquely from the largest $i$ if the leading exponent is positive, the smallest $i$ otherwise.

Clear all $K$ denominators $1+X^{ibp}$. The resulting Laurent polynomial has exponent range at most
$$
     bpK(K+1)/2+q/2<q.
$$
It vanishes at all nonidentity $q$th roots, since none of the denominators vanish there by (1). It also vanishes at one since $K\ge2$ leaves at least one denominator factor in every term. This is impossible.

For the non-explicit alternative, $Y$ on nonzero residues is a sum of at most four cyclic intervals with steps 1 and $p$. Indeed sum the positive gap and its negative, then delete the multiples of $p$ in each. Each list contributes whole periods, which give constants, and one interval. The [interval rank bound](rank-cover.md) gives rank at least $c\sqrt q$ for its dilates if nonconstant, but all dilates belong to the space of dimension $\delta+1$.

## 4. A different criterion for actual Lucas failures

Keep the two size inequalities in the statement. Instead of testing the rank, suppose $q\equiv3\bmod4$ and $2^j\equiv-1\bmod h$ for some $j$. This yields the following consequences for $n=pq$ or $2pq$ under [the Lucas hypotheses](spacing.md#3-from-a-missing-lucas-witness-to-a-target-vector).

* If $P$ is even or $4\mid Q$, failure requires an extreme sign prefix.
* For odd $PQ$, failure requires the same cell as the reference $-c$ in (4) there, identifying the two extremes.
* For $Q\equiv2\bmod4$ any two failures at the same $n$ have the same cell up to this identification.

These are statements about actual failures, not injectivity on all binary vectors. In the first two cases use the signed adjusted element in that argument, dividing by $1+c\eta_1$ in the second case. In the third case take the quotient of the elements from the two failures. Each resulting element is a square modulo four at two. Its valuations away from $q$ at odd places are even. Its signs, up to complement, give exactly the gap between the two prefixes being compared. The cited argument also gives $B(I)=0$ for this gap.

Norm this element to the real field of conductor $q$. Its signs are the projected $Y$ of §1 since each fiber has even size $p-1$. The norm is a square modulo four at two and retains even valuations at odd places away from $q$. The [self-pairing calculation](quarter-turn.md#1-a-pairing-at-conductor-q) applies with no assumption about the exponent of the norm at $q$. For clarity, pair the norm with each conjugate. Locally at $q$ the quotient by a conjugate is square since the residue action is trivial and a uniformizer $2-\eta_1$ at conductor $q$ changes by a square modulo the prime after taking the ratio. Thus the local bit is constant. All other finite bits vanish. Hence the binary autocorrelation of $Y$ on the cyclic group of order $h$ is constant.

Writing $Y$ as a polynomial in the cyclic coordinate, we obtain $Y(z)Y(z^{-1})=0$ for every nontrivial $h$th root in characteristic two. By the assumption on two this forces $Y(z)=0$. Since $h$ is odd these roots are distinct, so $Y$ is constant. Sections 1 and 2 finish the proof.

Run [the audit](audit_two_prime_separation.py) for finite checks. Through $q=601$, 582 conductors meet the two size inequalities and 272 of these pass the explicit rank criterion. The audit directly separates all 13,054 nontrivial gaps with constant projections across the 582 conductors. These arguments are on paper. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, tests and exposition.
