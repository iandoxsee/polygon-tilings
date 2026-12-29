# The central digit cannot occur

**Proof draft for independent review.** In the [two-level argument](separated.md) for a returning prime, the gap
$$
 2a\,|\lfloor 2qy\rfloor-(q-1)/2|^2\ \ge q
$$
holds **without the exception at zero**. This removes the condition $q>8a^2$ there. All hypotheses on the Lucas sequence and the proper level remain. There is no signature rank assumption. This does not exclude the other interior digits.

![Two units whose images both leave the allowed set](central.svg)

## A rotation obstruction

Let $a>1$ be odd and squarefree, $q=8Da+1$ prime, $D\ge1$. On the nonzero residues modulo $q$ let $H(x)$ indicate the upper half, using representatives in $1,\ldots,q-1$. Define the binary function
$$
 W(x)=\sum_{w\mid a}\big(H(wx)+H(2wx)\big)\pmod2 .
$$
**Lemma.** For a square root $r$ of $-1$ modulo $q$, the equality $W(rx)=W(x)$ cannot hold everywhere.

Here is why this suffices. At the central digit $g=\lfloor q/4\rfloor$ the [quarter-turn convolution](separated.md#a-third-gap-at-a-quarter-turn) gives $W*W=0$ on $\mathbb F_q^\times/\{\pm1\}$. Over characteristic two only the diagonal terms survive. For $q\equiv7\pmod8$ the square map on this group is bijective and $W$ would vanish, already excluded there. For $q\equiv1\pmod8$ its square fibres are pairs differing by $r$, hence $W(rx)=W(x)$. The returning-prime arithmetic gives $8a\mid q-1$ in this case. This is exactly the setting of the lemma.

## 1. A numerator made of units

Put $M=2a$, $S=\{i:1\le i<M,\ (i,M)=1\}$ and $U(X)=\sum_{i\in S}X^i$. The additive transform of $W$ at $z^{4a}$ for each nonidentity $q$th root $z$ in characteristic two is
$$
 \sum_{w\mid a}\frac{z^w}{1+z^{2w}} = \frac{U(z)}{1+z^M}.
$$
The first formula follows by summing the upper half at frequency $z^2$, which gives $1/(1+z)$, and replacing $a/w$ by $w$. In the common numerator the term for $w$ lists the odd multiples of $w$ below $M$. The multiplicity of odd $i$ is the number of divisors of $(i,a)$, odd precisely when $(i,a)=1$ by squarefreeness.

If $W$ is invariant under $r$, then so is its transform. Clearing denominators gives a polynomial identity modulo $X^q-1$, since the cleared equality holds also at 1 and all the roots are distinct. Write $\tau=Mr\bmod q$ and use symmetric differences of subsets of $\mathbb F_q$ to read the coefficients:
$$
 L:=S\mathbin{\triangle}(S+\tau)=rS\mathbin{\triangle}(rS+M)=rL+M. \tag{1}
$$
The last equality uses $r\tau=-M$. The final set denotes the image under the affine map $x\mapsto rx+M$.

## 2. If the translates are disjoint

Suppose $S$ and $S+\tau$ are disjoint. Then both sides of the first equality in (1) are disjoint unions, so we can compare their sums of squares **over $\mathbb F_q$**. Since $\tau=rM$, $r^2=-1$ and $\sum_{i\in S} i=M|S|/2$, this gives
$$
 4\sum_{i\in S}i^2-2M^2|S|=0\pmod q .
$$
But inclusion-exclusion and the sum-of-squares formula give
$$
 6\sum_{i\in S}i^2=2M^2\varphi(M)+M\prod_{p\mid M}(1-p).
$$
Indeed for $d\mid M$ the multiples of $d$ below $M$ contribute $2M^3/d-3M^2+Md$ to the left before weighting by $\mu(d)$. As $M$ is squarefree the two formulas would force $q\mid M\varphi(M)(\mu(M)-M)$, impossible since $1<M<q-1$.

## 3. If the translates overlap

A difference of elements of $S$ is even and has absolute value less than $M$. Change $r$ to $-r$ if necessary, permissible since $W$ is even. We may therefore take $\tau=2k$, $0<k<a$. In particular $ar\equiv k\pmod q$, so the positive representative of $r$ is
$$
 r=q-8Dk.
$$
This is odd. Now $L$ contains 1 and consists entirely of odd numbers in $[1,2a+2k)$ since there is no wrap. By (1) it contains $2a+r\bmod q$. This sum cannot wrap either, as subtracting $q$ would make it even. Consequently
$$
 r<2k,\qquad k>\frac{8D}{8D+2}a\ge\frac45 a.
$$

The first $2k$ positions in $L$ are just the units belonging to $S$. Choose the smallest power of two $t\ge4$ such that $rt>2(a+k)$. Then
$$
 2(a+k)<rt<q,\qquad t/2<2k-a .
$$
Indeed if $t=4$ then $4r<8k<q$, and $a\ge3$ with an integer $k$ strictly between $4a/5$ and $a$ requires $a\ge7$, so $2<2k-a$. Otherwise $rt\le4(a+k)<q$ by minimality. Since $r=8D(a-k)+1\ge9$ we have $t/2\le2(a+k)/r<4a/9<2k-a$.

The positions $a-t/2$ and $a+t/2$ are odd, coprime to $a$, and strictly between 0 and $2k$, so both belong to $L$. Their affine images in (1) differ by $rt$ modulo $q$. The difference of representatives is even, hence is $rt$ modulo $2q$. Yet both representatives lie in $[1,2(a+k))$ and $2(a+k)<rt<q$. This is impossible and proves the lemma.

The proof uses only the arithmetic constraints and the central-digit implication from the preceding draft. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and testing. No priority claim is made.

[Independent integer audit](audit_central.py) checks the common numerator, the failure of rotation invariance and the set and moment calculations at 2,243 pairs with $q\le25000$, of which 1,210 are outside the previous strict size condition. It finds 2,130 disjoint cases, 90 overlaps rejected by the image of 1, nine requiring the dyadic pair at $t=4$ and fourteen with larger $t$. These are checks on the rotation lemma alone.
