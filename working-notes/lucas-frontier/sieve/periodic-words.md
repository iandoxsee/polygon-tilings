# Recovering a cutoff from a periodic filter

This is an elementary proof of the word lemma in [the angle argument](angle-lock.md#3-reading-the-angle-from-a-periodic-word). It avoids primitive roots and polynomial multiplicities. It also gives a discrete alternative to integrating the two length functions. We take the earlier agreement of the masks up to a constant as input. The sign-rank estimate and number-field comparison are separate arguments.

Let $a>2$ be squarefree, $(a,q)=1$ and $u(y)=[(y,a)=1]$. Work modulo two. Write
$$
 W_L(y)=\sum_{i=0}^{L-1}u(y+q(i-\lfloor L/2\rfloor)),\qquad 0\le L\le a .
$$
The offsets are the first $L$ terms of $0,-1,1,-2,2,\ldots$, arranged in increasing order.

**Exact statement.** On any $a$ consecutive integers, two words differ by a constant if and only if the constant is zero and either the lengths coincide or the two lengths are $0,a$. See [block_iff](PeriodicSamples.lean).

![Shifts by five and three give just one allowed position among four.](periodic-words.svg)

## Why two shifts suffice

For $T_j u(y)=u(y+j)$, we claim
$$
 (1+T_j)(1+T_k)u\ne0\qquad(a\nmid 2j,\ a\nmid k)
$$
for positive integers $j,k$. A zero identity would remain zero on replacing each step by any multiple, by telescoping. Choose primes $p,r$ dividing $a$ with $p\nmid 2j$, $r\nmid k$. This uses squarefreeness.

* If $p\ne r$, take steps $j(a/p),k(a/r)$ at $y=pr$. Only the doubly shifted argument is a unit. The first step removes divisibility by $p$, the second by $r$, and neither changes the residue at any other prime.
* If $p=r$, take both steps equal to $jk(a/p)$ at $y=p$. The two middle terms cancel. The last argument is a unit since $p$ is odd, and the first is not.

This proves [mixed](PeriodicFilter.lean), including even $a$.

By periodicity one block tests all integers, and by substituting $y=qz$ we may take step one. The first difference of the word of length $2s+e$, $e=0,1$, is
$$
 W_{2s+e}(y+1)+W_{2s+e}(y)=u(y-s)+u(y+s+e).
$$
Equal differences for lengths $2s+e<2t+e$ give the forbidden mixed difference with steps $t-s,t+s+e$, unless the two lengths are $0,a$. For opposite parities the common difference is invariant under both $y\mapsto-y$ and $y\mapsto-1-y$, hence under a unit shift. At an interior length $L$ this contradicts the claim with $j=1,k=L$. Finally the two endpoint words are zero by pairing opposite units modulo $a$. This proves [ordered uniqueness](PeriodicWord.lean) and its converse.

## A discrete cutoff estimate

Let $q=2b+1$, and consider a folded cutoff $0\le k\le\lfloor aq/2\rfloor$. Write $k=mq+r$, $0\le r\le2b$, and set $t=\min(r,2b-r)$. At $1\le y\le b$, those positions $y+iq$ between $-k$ and $k$ use the first
$$
 L(y)=\begin{cases}
  2m+1 & y\le t,\\
  2m+2[r>b] & y>t
 \end{cases}
$$
offsets. Indeed the integers $i$ range from $-m-[y+r\ge q]$ to $m-[y>r]$. Thus the mask entry is $W_{L(y)}(y)$.

Suppose two masks agree up to a constant and all lengths of the second are interior. For $b\ge3a$, their cutoffs differ by **less than $3a$**. To see this, cut the positions at the two pivots. On a piece with at least $a$ positions the lengths must agree. The middle piece has opposite parities, so the pivots differ by less than $a$.

If $m$ agrees in both columns and the two remainders lie on the same side of $b$, this already suffices. On opposite sides the even lengths differ, so the final piece has fewer than $a$ entries. The two pivots are then within $a$ and $2a$ of $b$, which gives the bound on remainders. If $m$ differs, the initial piece has fewer than $a$ entries. Consequently the final piece has at least $a$ entries and $m+[r>b]$ agrees in the two columns. Their cutoffs differ from this common multiple of $q$ by $t$ or $-t-1$, with the smaller pivot at most $a-1$ and the larger at most $2a-2$. This proves the bound.

For a constant mask, $b\ge2a$ suffices to give $|2k+1|<2a$ or $|2k+1-aq|<2a$. Indeed at least one of the two pieces has length at least $a$, so its length value is 0 or $a$. The two length values differ by one, so the other piece has size less than $a$. If the initial piece is long then $2m+1=a$ and $2k+1=aq\pm2(b-t)$. Otherwise $2(m+[r>b])$ is 0 or $a$, and $2k+1$ differs by $\pm(2t+1)$ from the corresponding endpoint 0 or $aq$.

[PeriodicGap.lean](PeriodicGap.lean) checks both estimates starting from the displayed column representation. [PeriodicPositions.lean](PeriodicPositions.lean) checks the exact equivalence between $|y+iq|\le k$ and $0\le i+\lfloor L(y)/2\rfloor<L(y)$ for these parameters. Passing from the list of positions to the sum and the number-field inputs remain on paper. For the interior references in §3 of the angle draft the lengths are interior, since the folded references $aq/6,aq/3$ lie between $q/2$ and $(a-1)q/2$ for $a\ge3$.

## Verification

With the [project dependencies](../../lean/) installed, run from this directory

~~~sh
set -o pipefail
bash verify_words.sh | diff - words-lean.txt
~~~

[Recorded output](words-lean.txt). The files use Lean 4.24.0. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and formalization. No priority claim is made.
