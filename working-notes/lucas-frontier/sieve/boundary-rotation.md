# Detecting a rotated prefix by its boundary

**Proof draft.** Let $p>20000$ be prime. Assume $p\le104976$ or $(p-1)/t_p\ge4$ for the [signature period](sparse-steps.md#2-the-period-from-a-single-prime). Write $h=(p-1)/2$. Count nonzero residues up to sign with binary multiplicities. Let $F$ select the integers $1\le j\le n$ with $d\nmid j$ and $p\nmid j$. Suppose
$$
                      Y(x)=F(x)+F(x/d)
$$
is orthogonal to all translates of the odd primitive-root sine signature $s_g(x)=\lfloor g(x\bmod p)/p\rfloor\bmod2$ on opposite pairs. Then the only possibilities are

| Step | Range | Possible $n$ |
|---|---|---|
| $d=3$ | $0\le n\le(3p-1)/2$ | $0,(3p-1)/2$ |
| $d=2$ | $0\le n<2p$ | $0,p-2,p-1,p,p+1,2p-1$ |

The application is to [three-step sine sums](aligned-neighbors.md) and their four-step counterparts. The key is that $Y$ has few changes under addition by $d^2$. A multiplicative symmetry repeats this small boundary in a second direction. The two directions force the word to have just a few exceptions to a constant. Near an endpoint we can see the exceptions explicitly.

![Overlapping positions cancel in the difference of the lists.](boundary-rotation.svg)

## 1. Obtaining a small color

Write $f_i$ for the prefix of opposite pairs through $i$ and $\rho(j)=\min(j\bmod p,p-1-(j\bmod p))$. Folding and deleting multiples of $d$ gives
$$
 F(x)=f_R(x)+f_L(x/d),\qquad R=\rho(n),\quad L=\rho(\lfloor n/d\rfloor).
$$
Extend by zero at zero, equivalently include the center in both intervals. The four intervals of $Y$ have steps $1,d,d,d^2$. A difference with step $d^2$ thus has support at most $A=2(d+1)^2$ by the two ends of each interval.


The [period argument](sparse-steps.md#2-the-period-from-a-single-prime) gives a symmetry subgroup of size at least $(p-1)/t_p$ on the full nonzero residues. For $p>104976$ this gives a symmetry other than $\pm1$. We can apply the [small boundary proof](six-symmetries.md#4-small-boundary) to $Y(d^2x)$ with $A\le32$. Indeed $2A^3<p$. If every symmetry had a rational representative of height at most $A$, each square would agree over the rationals with its own representative by cross multiplication. Repeated squaring from a representative other than $\pm1$ makes this impossible. Thus some direction has no relation with both coordinates bounded by $A$. As in the cited proof, lift the boundary walks in the grid of these two directions. Their bounding rectangles have combined area at most $A^2/4$. Hence **$Y$ or its complement has weight at most 256** on all residues.

For the finite range we get the stronger conclusion $Y=0$. A trivial polynomial gcd gives this directly. With at least 128 symmetries use the [sparse array lemma](sparse-steps.md#1-a-sparse-array-lemma) with the single difference of step $d^2$, since $2\cdot 2A\le128$. This gives constancy off zero, hence zero by the odd signature weight. For each remaining prime use the [row argument](sparse-steps.md#3-testing-nine-disjoint-sets-of-rows). Find $A+1$ disjoint spanning sets of rows $A_x+A_{x+d^2}$ in the binary quotient by that gcd, $1\le x<p-d^2$. A nonzero functional would give at least $A+1$ changes. The [three-step](audit_aligned_neighbors.py) and [two-step](audit_quarter_rows.py) checks use Python 3.10 or later with SymPy, assertions enabled. Both checks find exactly two primes requiring rows, 29581 and 85933. In particular $Y$ again has a nontrivial symmetry.

## 2. Locating the cutoff

On $1\le x\le h$ write
$$
           Y(dx)=f_R(dx)+f_L(x)+f_R(x)+f_L(x/d).
$$
The first three terms together have at most five changes. Indeed the first has at most $d$ by following the centered interval through successive half periods, and the next two at most one each.

* For $d=2$ use $1\le x\le\min(2L,2(h-L))$. Here $f_L(x/2)$ is one for even $x$ and zero for odd $x$ since $(p-x)/2>L$.
* For $d=3$ use $\max(0,3L-p)<x\le\min(3L,h)$. Here $f_L(x/3)$ is one when $3\mid x$ and zero when $3\mid x+p$, since $L<(x+p)/3\le h$ in the latter case.

On each of at most six constant runs of the other terms, either color occurs at least once per $d$ consecutive positions. Hence the length is at most $d(256+6)$. For $d=3$ the interval has length $3L,h$ or $3(h-L)+1$, and $h$ is too large. In both cases $L\le262$ or $h-L\le262$.

## 3. Ruling out the short exceptions

In each resulting range describe $F$ up to a constant on nonzero residues and a common scaling. A list represents both signs of its entries.

* For $d=3$ we have $L=\lfloor n/3\rfloor$. At the low end take the list through $n$ omitting multiples of three. At the high end the full list through $(3p-1)/2$ cancels by $R=L=h$. Multiplying its omitted tail by $-2$ gives the odd numbers up to $3p-2n-2$ omitting multiples of three.
* For $d=2$ and $L\le262$ take the odds through $n$ near zero, or the odds strictly below $2p-n$ near the upper end by reflecting the omitted tail around $p$. The full list through $2p-1$ cancels in pairs.
* For $d=2$ and $h-L\le262$, the odds through $p$ contribute the constant one. The difference from this list consists of positions $p-2i$ or $p+2i$ for $i=1,\ldots,k$, ignoring $p$. Divide by two up to sign to get the consecutive list through $k$. It is empty precisely for $p-2\le n\le p+1$.


If the resulting list $T$ is nonempty, let $M=d\max T$. Then $M<4800$ by the bounds on $L$. In the rescaled coordinates the support of $Y$ is the symmetric difference of $T$ and $dT$, up to signs. It includes $M$ and every integer through $M/d$ coprime to six. Thus $Y\ne0$, impossible in the finite range.

Otherwise $p>104976$. Choose a symmetry represented up to sign by $w>1$ with $w\le h$. Since 1 is in the support, $w\le M$. If $w\le4$ or $M<30$, multiplying $M$ by $w$ puts it strictly between $M$ and $p-M$, a contradiction. In the remaining case take the first integer $z>M/w$ coprime to six. Then $z\le M/5+4\le M/3$, so $z$ belongs to the support. But $M<wz\le M+4w\le5M<p-M$, again impossible. The lists must be empty, giving exactly the table.

The paper argument includes the indicated finite checks and relies on the cited results. No end-to-end Lean verification or priority claim is made. Ian Doxsee used Astra 6.3 extensively.
