# A square-root bound after removing the self-dual characters

**Proof draft for independent review.** Fix coprime nonzero integers $P,Q$ with $P^2<4Q$, nontorsion characteristic-root ratio and $Q\not\equiv2\bmod4$. Use $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Failure at $n$ means that no prime outside $P^2-4Q$ first divides $U$ at index $n$ to odd order.

The [first jump bound](first-jumps.md) requires many missing unit signatures at a failure. But most might lie on characters that cannot explain it. [The earlier projection](rigid.md#5-what-a-fixed-complex-sequence-would-require) handled that issue at the cost of a much smaller exponent. We recover the square-root exponent **after** projection, for every fixed bound on the number of distinct prime factors. All primes and exponents may vary.

![A projected row and the four corners of a difference](projected-rank.svg)

## 1. The Lucas consequence

Put $G=(\mathbb Z/n)^\times/\{\pm1\}=O\times T$ with $O$ odd and $T$ the Sylow 2-subgroup. Let $E$ be the binary space of signatures of units of the maximal real subfield of the $n$th cyclotomic field, or a translation-stable subspace. For a character $\chi$ of $O$ over $\overline{\mathbb F}_2$, let $d_\chi$ be the codimension of the evaluated space $E_\chi$ in $\overline{\mathbb F}_2[T]$, extending scalars. Call $\chi$ self-dual here if $\chi^{-1}=\chi^{2^j}$ for some $j\ge0$.

Fix $0<\epsilon\le1/2$ and a bound $w$ on $\omega(n)$. At sufficiently large failures with $\omega(n)\le w$ we claim
$$
  |T|\,\#\{\chi\text{ not self-dual}: d_{\chi^{-1}}>(1-\epsilon)|T|\}
                   \gg_{P,Q,w,\epsilon} \sqrt n .                 \tag{1}
$$
In particular the **total deficiency just on these inverse characters** must be $\gg\sqrt n$. A general upper bound or an independent way to exclude the surviving characters is still needed for [Granville's conjecture, §7](https://arxiv.org/abs/1212.6306).

Use the [arithmetic comparison](first-jumps.md#1-sign-vectors-supplied-by-a-failure). Write $F$ for the even binary step function on the circle with jumps at $\pm\theta$, where $\theta=\arccos(|P|/(2\sqrt Q))/\pi$ is irrational, and possibly at $\pm1/3$ or $\pm1/6$. Additive constants do not matter. At failure the sign differences $v(x)=F(jx/n)+F(x/n)$ for $j\in J$ satisfy $vv^*=v E^*=0$ in the binary group algebra, with star denoting inversion, by [Hilbert reciprocity](self-pairing.md#1-zero-autocorrelation). Here $J=G$ or $n=m q^e$ with $q$ an odd prime, $(q,m)=1$, $m\le q+1$, and $J$ the kernel of reduction modulo $m$ up to sign. Put $m=1$ when $J=G$.

Let $r$ be the rank of $T$, $s$ the least power of two at least $\max(1,r/\epsilon)$ and $D=T[s]$. Its size is bounded since $r\le w+1$. By the [leading monomial argument](partial-characters.md#1-a-surviving-component-needs-many-missing-signs), summing $v$ over $D$-cosets leaves only characters counted in (1). Indeed a surviving monomial has weight below $\epsilon$, so the leading monomial has weight below $\epsilon$. At a self-dual character its product with the inverted leading monomial survives, contradicting $vv^*=0$. Its translates span more than $(1-\epsilon)|T|$ dimensions before projection, all perpendicular to the inverse unit component. Each character accounts for at most $|T|/|D|$ dimensions after projection. Thus (1) follows from the next lemma.

## 2. The interval lemma

For **any** subgroup $D\le G$ of bounded order put
$$
 H(x)=\sum_{a\in D}F(ax/n),\quad
 W=\langle H(ijx)+H(ix):i\in G,\ j\in J\rangle_{\mathbb F_2}.
$$
We claim $\dim W\gg\sqrt n$ for bounded $\omega(n)$ with the fixed jumps above. The constants may depend on $F$ and the two bounds. The earlier guaranteed scale in [rigid, §1](rigid.md#1-projected-rank) was $n^{1/(60|D|)}$ for the corresponding 2-subgroups.

Each term has one direction in which a short shift changes few entries. Apply a difference in every direction. The resulting rows are short. We preserve many crossings of $\theta$ in the identity term, so collectively the rows occupy many columns. A basis has to cover all those columns. This adapts [the prime covering argument](rank-cover.md) to a grid with missing points.

For the picture use $n=143$, $D=\{1,12\}$, $i=7$ and the test prefix $\|t\|<\sqrt2/5$. Indeed $12^2\equiv1$ modulo 143. With shifts 2 and 24 all four corners are units. Only one of the eight bits is one. The picture illustrates the operation, without using the large shifts chosen for the asymptotic proof.

## 3. Choosing the shifts

Suppose instead that $\dim W/\sqrt n\to0$ on a sequence. Pass to subsequences with $|D|$ fixed, label its elements, and take representatives among the units modulo $n$. For each ratio $a/b$, the additive orders of $a/b-1$ and $a/b+1$ in $\mathbb Z/n$ may each be assumed constant or tending to infinity. Group $a,b$ together if one of these orders is bounded. This is an equivalence relation by expanding the difference of two products. Orient the signs in each class relative to its representative $b$, taking $1$ for the identity class. Then
$$
                  a=b+n u_a/g \pmod n
$$
for a common fixed divisor $g$ of $n$, with fixed distinct $u_a\bmod g$ within each class. Take the least common multiple of the bounded orders and pass to a subsequence. We may assume $m$ constant or tending to infinity.

Call a residue sequence $z$ separated if for each fixed nonzero integer $l$ the least absolute residue $|lz|_n$ tends to infinity. Every member $a$ outside the identity class, and its inverse, is separated. Indeed a bounded relation $la=c\bmod n$ on a subsequence gives $l^{2|D|}=c^{2|D|}$ as integers by raising to that power. Thus $c=\pm l$, contradicting the choice of class. If $m$ grows it too is separated since $m\le2\sqrt n$.

Choose a fixed positive integer $R$ divisible by $g$, by $m$ when constant, and by every prime up to $2^{|D|+1}$. Use shifts
$$
                  R,\qquad k_b R/b\quad (b\ne1),\qquad k_* Rm\quad(m\to\infty),
$$
one per class plus the indicated extra shift. Choose fixed positive integer multipliers so every nonempty subset sum **excluding the first shift** is separated. First take a diagonal subsequence on which for each integer linear combination of the directions and each fixed multiple the absolute residues are bounded or tend to infinity. Add directions successively. For each previous subset sum there is at most one forbidden multiplier of the new direction, since two would give a bounded nonzero multiple of that direction by clearing the two fixed multipliers. This leaves a positive choice at each stage.

Let $B=\lfloor\sqrt n/(10R)\rfloor$. For $B<i\le2B$, a separated sum $z$, and any target $\alpha$ on the circle,
$$
             \|iz/n-\alpha\|\le C B/n
$$
holds for only $o(B)$ indices, uniformly in $\alpha$ for fixed $C$. Otherwise two hits are separated by a bounded positive gap $l$, fixed on a subsequence, with $u=|lz|_n\le2CB$. But $u\to\infty$. In each progression modulo $l$ the successive unwrapped steps have magnitude $u/n$, with total travel $O(B^2/n)=O(1)$. This gives only $O(1+B/u)$ hits per progression, a contradiction.

## 4. Preserving the crossings

Use the matrix $H(ix)$, with rows indexed by units $B<i\le2B$. Apply the product of additive differences $\Delta_z f(x)=f(x+z)+f(x)$ in all the chosen shifts to its columns, keeping only $x$ for which every corner is a unit. Its rank is at most $\dim W$. Indeed one shift is a multiple of $m$, so each column is a sum of pairs with ratio in $J$ viewed as functions of $i$, restricted to the chosen rows.

Each output row has $O(B)$ nonzero entries. For a term $a$ in class $b$ take its own difference first. Its arguments differ by $ik_b R/n$ modulo one, with $k_1=1$. The first argument must therefore lie within $O(B/n)$ of a jump to contribute. All remaining shifts give only boundedly many copies.

For each row look at
$$
          n\theta-iR< y=ix\bmod n <n\theta.
$$
There are $\gg B$ choices with every corner a unit. Indeed the number of corners is at most $2^{|D|+1}$ and all coincide modulo primes up to this bound. For each larger prime divisor at least one residue remains. Inclusion-exclusion over at most $w$ primes gives a uniformly positive density and bounded error. There are also $\gg B$ unit rows by the same argument.

The identity term crosses $\theta$ on the first shift. No other member of its class crosses any boundary at this unshifted pair for large $n$. Its argument differs by $u_a ix/g$ modulo one, a nonzero fraction of bounded denominator since $i,x$ are units. No jump differs from $\theta$ by such a fraction. At a copy translated by a nonempty sum $z$ of the other shifts, a crossing by a member of this class requires $iz/n$ within $O(B/n)$ of a jump minus $\theta$ plus a multiple of $1/g$. All shifts are multiples of $g$ modulo $n$. By §3 this discards only $o(B)$ rows in total.

For a term $a$ outside that class take its own difference first. At a fixed translated copy, contributing requires $ay\bmod n$ in an interval of length $O(B)$, while $y$ already lies in an interval of length $O(B)$. There are $o(B)$ such points uniformly in the interval locations. Otherwise two $y$'s have a bounded positive gap $l$ with $|la|_n=O(B)$. The progression argument of §3 applies verbatim since $a$ is separated. Thus $\gg B^2$ incidences survive in the output.

## 5. Counting columns at a composite modulus

In §4 we can restrict to $n\theta-i<y<n\theta$ throughout. This still gives $\gg B^2$ incidences, since the interval still has length at least $B$. Put $e_0=\lfloor n\theta\rfloor$. At a given column $x$ each of these hits gives
$$
         B<i\le 2B,\qquad |u|\le2B,\qquad u= y-e_0\equiv ix-e_0\bmod n.
$$
All points $(i,u)$ are collinear. A determinant of two differences is divisible by $n$ and has magnitude at most $8B^2<n$. With $t+1$ or more hits, the shortest consecutive horizontal step $d$ satisfies $1\le d\le B/t$. Its vertical step $r$ satisfies $|r|\le4B/t$ by collinearity and monotonicity. Thus $dx\equiv r\bmod n$.

For each such $d$ put $b=\gcd(d,n)$ and $L=B/t$ (a real number). The only possible $r$ are multiples of $b$ in $[-4L,4L]$. Each admits $b$ solutions modulo $n$, giving at most $b(2\lfloor 4L/b\rfloor+1)\le 8L+b\le9L$ columns. This compensation for the failure to cancel $d$ is why the prime bound survives. Consequently at most $9B^2/t^2$ columns have at least $t+1$ hits. Summing the tail, columns of multiplicity above $M$ contribute $O(B^2/M)$ hits. Choose $M$ sufficiently large and fixed. There remain $\gg B^2$ distinct occupied columns. A row basis covers them all, and each basis row covers $O(B)$ columns. This gives rank $\gg B\gg\sqrt n$, the desired contradiction.

**Scope.** The argument uses the fixed irrational jump specifically to distinguish a translated copy within the identity class. For $Q\equiv2\bmod4$ and a fixed prime $p$ with $p^2\mid n$, apply the result at $n/p$ to the [sampled recurrence](class-growth.md#6-repeated-primes-in-the-remaining-complex-family). Its second coefficient is divisible by four. This does not justify a uniform bound for moving sampling primes.

**Verification.** [CompositeLine.lean](CompositeLine.lean) checks collinearity, the short step, and a bounded injective encoding of the possible columns at fixed $d$ ([axioms](composite-line-lean.txt)). The covering argument and arithmetic remain paper proofs. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex helped develop and check these drafts.

## 6. Letting the number of primes grow

We can make the preceding proof quantitative. Allow $d=|D|\le\sqrt{\log\log n}$ and $\omega(n)\le 3+\log_2 d$. Then
$$
                   \dim W\ \ge\ n^{1/2-o(1)}.                 \tag{2}
$$
With $D=T[s]$ as in §1 the bound on $\omega(n)$ is automatic. Indeed the unit group before folding has 2-rank at least $\omega(n)-1$ by the Chinese remainder theorem, and folding loses at most one. For $r>0$, $d\ge 2^r$. Therefore (1) holds with $\sqrt n$ replaced by $n^{1/2-o(1)}$ under this size condition on $D$. For example $r\log(2+r)=o(\log\log\log n)$ suffices for fixed $\epsilon$. This is slow growth, but permits an unbounded number of primes.

**Replacing the subsequence.** Start with $M=\exp((\log n)^{1/4})$. Consider the additive orders of $a\pm1$ for $a\in D$ and the integer $m$. Include both signs so this list covers every ratio. While the interval $(M,M^{1000d}]$ contains a listed number, replace $M$ by $M^{1000d}$. There are at most $2d+1$ replacements, so
$$
       \log M\le (\log n)^{1/4}(1000d)^{2d+1}
                =(\log n)^{1/4+o(1)}.
$$
In particular every fixed power of $M^{d^2}$ is $n^{o(1)}$.

Group ratios whose additive difference from $1$ or $-1$ has order at most $M$. Transitivity follows since the product gives order at most $M^2$ and the intervening range is empty. Take $g$ the lcm of the orders needed for the $d$ oriented elements relative to their class representatives, so $g\le M^d$. Use $R$ equal to $g$ times the product of primes up to $2^{d+1}$, times $m$ if $m\le M$. Thus $R\le M^{d+2}$ for large $n$. Include the extra shift when $m>M$.

Call a direction $z$ good if $|lz|_n>K$ for all $1\le l\le K$, with $K=M^{20d+100}$. All the individual members outside the identity class are good by the power argument of §3. Choose $1\le k_b,k_*\le M$ so every nonempty subset sum of the shifts other than $R$ is good. For a previous subset sum at most one value is forbidden. Indeed two bad values give
$$
                 L z_0\equiv c\bmod n,\qquad
     1\le L\le K^2 MR,\qquad |c|\le 2K^2 ,
$$
where $z_0=b^{-1}$ or $m$, by multiplying the two congruences by the opposite testing integers and subtracting, then adjusting signs. For $b^{-1}$, raising to $2d$ gives equality of the integer powers of $L,c$ since both are less than $n$. This would give additive order at most $K^2 MR<M^{1000d}$ for $b^{-1}\pm1$, impossible. For $m$ use $m>M^{1000d}$ and $Lm\le 2K^2MR\sqrt n=o(n)$. Fewer than $M-1$ values are forbidden in total.

**Counting with room to spare.** Keep $B=\lfloor\sqrt n/(10R)\rfloor$. For a good $z$, in any interval of length at most $2B$ there are at most $B/M^{d+5}$ integers $i$ with $iz\bmod n$ in any interval of length $10MRB$. Otherwise two hits have gap $l\le 4M^{d+5}$ and $K<u=|lz|_n\le 10MRB$. In each progression modulo $l$ the travel in turns is $O(1+MRB^2/n)=O(M)$, giving in total
$$
                O(M^{d+6}(1+MRB/K))=o(B/M^{d+5})
$$
hits. This applies to both exclusions in §4, using the narrower strip in §5. Even counting all $g$ possible offsets for each translated identity-class term, the number of tests is $O(g d 2^{d+1})\le M^{d+1}$ for large $n$.

For the unshifted identity class we need separation of the irrational jump from other jumps plus fractions of denominator $g$. Nonzero rational offsets at the same jump are separated by at least $1/g$. Other distances are $\gg g^{-C}$ for some fixed $C$, using $\|k\theta\|\gg |k|^{-C+1}$ for nonzero integers $k$ from [linear forms in logarithms](growing-signs.md#1-the-quantitative-interval-statement), clearing also the factor six. These exceed $10MRB/n$. Thus the only costs are at most $B/M^4$ bad rows and at most $B/M^4$ further losses per retained row.

For the unit sieve, the smallest permitted proportion at each prime is at least $1/(2^{d+1}+1)$ and the expansion error is at most $(2^{d+1}+1)^{\omega(n)}=M^{o(1)}$. We have at least $B/M$ unit rows and at least $B/M$ permitted points in the narrow strip per row before the losses. Thus there are $\gg B^2/M^2$ surviving incidences. In the tail estimate of §5 use multiplicity cutoff $\lceil M^3\rceil$, giving $\gg B^2/M^5$ occupied columns. Each row has weight $O(d2^{d+1}MRB)$. The rank is at least a constant times $B/(M^7 R)=n^{1/2-o(1)}$.

**Moving samples.** For $Q\equiv2\bmod4$ let $p^2\mid n$, $N=n/p$. At the sampled index $N$ the only jumps are at $\pm p\theta$ modulo one. If $p\le N^\kappa$ with $\kappa>0$ sufficiently small depending on the original coefficients, (2) remains valid at $N$ under the size conditions there. Indeed the required separation in the unshifted class is at least a constant times $(pg)^{-C}$ by the same logarithm estimate. Take $\kappa<1/(3C)$ and replace $n$ throughout the counting proof by $N$. This also separates the two jumps from one another. All other interval counts are uniform in the target. The rank is measured at $N$, with no assertion for larger sampling primes.

Run `python3 -B audit_projected_rank.py`. The [script](audit_projected_rank.py) compares the full matrix with its quotient in 1,546 examples through 300, including 508 inertia comparisons. There are 51 zero ranks among these small tests. It also checks 589,020 modular-line lists of two or more hits. These are diagnostics only.

## A separate Lean check on the previous squareful argument

For the [three-copy proof](third-power.md#1-a-common-reduction), the lower bound on the least common multiple of distinct Mersenne orders $b=2^u-1<2^v-1$ can be sharpened from $>b^2$ to $b(b+2)$. If both divide an integer prime to three, both exponents are odd, and the bound improves to $b(4b+3)$, attained at $v=u+2$. For example $7$ and $31$ require a common multiple of at least $217$. The identity for the gcd reduces the estimates to $v-u$ being at least the gcd of the exponents, or twice their gcd for odd exponents. [MersenneOrders.lean](MersenneOrders.lean) checks the bounds, the resulting uniqueness test and a Frobenius exclusion ([axioms](mersenne-orders-lean.txt)). Different components with the same order still require the separate argument in that draft.
