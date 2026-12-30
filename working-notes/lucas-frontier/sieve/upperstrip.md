# The opposite end at two arbitrary odd primes

**Proof draft.** Keep the [first strip](firststrip.md) hypotheses for $n=pq,2pq>30$, $5\le p<q$ odd primes, $P$ even or $4\mid Q$. Write $N=pq$ and $z=s(P^2/Q-2)$ as there. Suppose
$$
           -2\cos(\pi/N)<z<-2\cos(\pi/p).
$$
**A witness exists if $p\equiv3,5\bmod8$.** The smaller prime rules out all but one error at the end of a complete block. That error, if present, must have the same residue as $q$ to the precision needed in the final test.

![A complete block and one possible change.](upperstrip.svg)

## 1. Folding leaves at most one error

The suffix of embeddings with $\eta_j<z$ is nonempty. Put $x=N-2j$. In increasing order this gives the odd numbers up to a cutoff below $q$, with multiples of $p$ deleted. Write $I$ for this list, $w$ for its size modulo two. Use the [sine equations](firststrip.md#1-why-the-local-equations-hold) conjugating the tested units by multiplier $-2$. The units from conductors $N,p$ still agree at the returning prime. The test of $-1$ is unchanged.

The computation through [equation (1)](firststrip.md#2-the-smaller-prime-fixes-the-incomplete-block) used only that each entry was positive, prime to $p$ and less than $q$. It gives
$$
 \sum_{x\in I}\lfloor rx/N\rfloor=w\lfloor r/p\rfloor\bmod2
                 \qquad(\gcd(r,N)=1). \tag{1}
$$
This works even for even $r$ by adding $N$, since all entries are odd. Also the sum of $S_p(r,x)$ equals $w S_p(r,1)$ for every odd $r$ prime to $p$ by lifting modulo $2p$. If $w=1$, then $q\equiv3\bmod4$ and $q\equiv\delta=\pm1\bmod p$. In this case $f(1)=\sum_{x\in I}[x]_p$ modulo two is one for $\delta=1$ and zero for $\delta=-1$.

Write the unsieved list as the first $l$ odd numbers. Put $h=(p-1)/2$ and $u=\min([l]_p,p-[l]_p)$. In the $p$-signs each block of $p$ positions cancels by opposite pairs after deleting the middle multiple of $p$. The remainder folds to the first $u$ odds. Thus $u\equiv w\bmod2$.

If $w=0$, divide by two modulo sign. The first $u$ odds become the last $u$ positions in $1,\ldots,h$. The translated middle-third masks sum to zero since each is a difference of two sine signs. The [dyadic theorem](dyadic.md) forces $u=0$ or $h$. The full list gives the nontrivial Legendre bit on the sine signs by Eisenstein's lemma, so $u=0$.

If $w=1$, then $u=1$. Suppose $u>1$. The list $3,5,\ldots,2u-1$ has zero sum against every trace bit $|ax|_p\bmod2$ by the double-angle identity applied to the sine sums. Choose $\epsilon=\pm1$ with $4\mid u-\epsilon$ and put $L=2^{v_2(u-\epsilon)}$. At $a=1/(2L)$ the bit on odd $x<p$ is
$$
 H(cx)=[L<(cx\bmod4L)<3L],\qquad cp\equiv1\bmod4L
$$
by [the inverse-power formula](two-masks.md#1-why-inverse-powers-of-two-help). On the first $u-\epsilon$ odds this periodic expression has even weight. Each block of $L$ odds hits all odd classes up to sign, giving $L/2$ ones. To obtain our list toggle 1 and $2(u-\epsilon)+\epsilon$. Their arguments are $c$ and $2L+\epsilon c$ modulo $4L$, giving complementary bits. This contradicts zero. Only the periodic expression is used at a formally added endpoint.

Thus $I$ consists of the odd $x<2pb$ with $p\nmid x$, toggling just $X=2pb+e$ with $e=\pm1$ if $w=1$. Here $b>0$, since a singleton 1 fails (1) at $r=p+1$.

## 2. Determine the position of the error

Suppose $w=1$. Write $q=2pA+\delta$, set $B=2^{v_2(b)}$ and use powers of two
$$
 2\le D\le4B,\quad c=c_0+Dk,\quad 0<c_0<D,\quad
 r=(1+cq)/D\in\mathbb Z,\qquad 0\le k<p .
$$
Omit $p\mid r$. In (1) replace each floor on the left by $\lfloor cx/(Dp)\rfloor$ as in the first strip. If the deleted endpoint is $q$ this works before deletion too since $p\nmid r$.

For $D\le2B$ the complete part contributes zero. In a period of length $Dp$ pair $x$ with $Dp-x$, giving $c-1$ since $x,c$ are odd and $D$ even. An odd midpoint is a deleted multiple of $p$. Translation adds an even total since the period has $D(p-1)/2$ retained entries. At $D=4B$ the same zero holds for $p\nmid c$. Subtract the even positions from all positions. The two sums have identical parity by [equation (3)](firststrip.md#3-turn-a-complete-block-into-a-legendre-symbol), first with block parameter $2b$, then with $b$.

At $D=2$ the toggle contributes $b-[e=-1]$. The target $\lfloor r/p\rfloor$ is odd. Indeed for $\delta=1$ use $k=0$ giving $A$ odd, and for $\delta=-1$ use $k=1$ giving $3A-1$ with $A$ even.

Thus $e=1$ for odd $b$ and $e=-1$ for even $b$. In the latter case $f(1)=0$ since each full block contributes $h\bmod2$ and the toggle has residue $p-1$. Hence $\delta=-1$.

For odd $b$ suppose $\delta=-1$. At $D=4$, $c_0=1$, and $k=1,\ldots,p-1$ give $\lfloor r/p\rfloor$ of constant parity since $r(0)\equiv0\bmod p$ and $q\equiv-1\bmod p$. The toggle contributes
$$
            \left\lfloor cb/2+c/(4p)\right\rfloor .
$$
Its parity changes once between $k=h$ and $h+1$. Each side contains $h\ge2$ indices, and only one has $p\mid c$. This is impossible. Thus in all cases $\delta=e$ and $A\equiv b\bmod2$.

We claim $A\equiv b\bmod 2B$. For odd $b$ this is already true. Otherwise $\delta=e=-1$. For each successive $D=4,8,\ldots,2B$, suppose $A\equiv b\bmod D/2$. Then $D/2\mid A$ and $c_0=1$. Use $k=1$. The toggle and target floors are
$$
              2cb/D-1,\qquad 2cA/D-1 ,
$$
since the subtracted fractions $c/(Dp)$ and $(c-1)/(Dp)$ lie strictly between zero and one. Thus $A\equiv b\bmod D$ by parity, proving the claim.

Finally take $D=4B$. Now $q\equiv 2B+\delta\bmod4B$, so $c_0=2B-\delta$. Take $k=0$ or 1 avoiding $p\mid c$. Both give $p\nmid r$ since $2r\equiv\delta(1+2k)\bmod p$. The two floors are
$$
 \left\lfloor cb/(2B)+ce/(4Bp)\right\rfloor,\qquad
 \left\lfloor cA/(2B)+(1+c\delta)/(4Bp)\right\rfloor.
$$
The main terms are half-integral and both corrections have magnitude less than $1/2$. Thus $A\equiv b\bmod4B$ and $X\equiv q\bmod8B$.

## 3. A final trace

By (1) on odd representatives and the double-angle identity,
$$
                  \sum_{x\in I}|ax|_N=w|aq|_N\bmod2
$$
for every unit $a$. Take $a=1/(4B)$, where $B=2^{v_2(b)}$ also in the even-size case. If the toggle is present it cancels the right side by $X\equiv q\bmod8B$ and the inverse-power formula at modulus $N$. Here $X,q<N$.

Let $cN\equiv1\bmod8B$. By [the odd-block identity](two-masks.md#3-the-upper-cutoffs) on the first $B$ odd entries the sum is $(c^2-1)/8\bmod2$. In fact this holds for the first $vB$ odd entries whenever $v$ is odd. In blocks of $B$ odds, the second block is the complement of the first in reverse order by reflection about $2B$. Translation by $4B$ complements each bit. Thus the first four block weights are $a_0,B-a_0,B-a_0,a_0$ and repeat, giving the assertion even for $B=1$.

The complete part uses $pb/B$ blocks with coefficient $c$, then removes $b/B$ blocks with coefficient $pc$. Both counts are odd. The net parity is $(p^2-1)/8$, a contradiction for $p\equiv3,5\bmod8$.

For $p\equiv1,7\bmod8$ the block restrictions still apply but this last test vanishes. The [finite audit](audit_upperstrip.py) checks (1) directly on the claimed classes. The proof is on paper. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, checks and writing.

The audit tested 32,645 upper prefixes on 526 prime pairs with $5\le p<q<200$ and $p\equiv3,5\bmod8$.
