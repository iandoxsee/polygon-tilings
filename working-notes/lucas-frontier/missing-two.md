# Odd indices with a missing factor of four

**Proposed theorem for review.** Let $4\mid P$, $Q=h^2D$ with $h$ odd, $D$ odd squarefree, $D\equiv3\bmod4$, $(P,Q)=1$ and $P^2>4Q$. We claim a primitive prime outside the discriminant occurring with odd multiplicity at **every odd multiple of $D$**. For example, $P=4,Q=3$ gives $U_n=(3^n-1)/2$. This argument covers $3,9,15,21,27,\ldots$ while the earlier [larger-step argument](four-d.md) covered multiples of 24 for this sequence.

Normalize $P>0$ and sample down to $m=\operatorname{rad}(n)$ as in [the odd proof](quadratic.md). If $m=3$ then $D=3$ and $U_3=P^2-Q\equiv5\bmod8$ has an odd prime to odd exponent. It is coprime to $P$ and to the discriminant since any common prime with the latter would divide $3Q$, already coprime to $U_3$. Henceforth $m>3$.

## 1. The two signs at conductor $4m$

Put $L=4m$, $K_t=\mathbb Q(\zeta_t+\zeta_t^{-1})$, $\xi=\zeta_m+\zeta_m^{-1}$ and $H=|h|\sqrt D$. The character $\chi=(4D/\cdot)$ gives $H\in K_L$ by the Gauss sum. Changing only the residue modulo four from 1 to 3 changes its sign, so $K_m(H)=K_L$ by degree. For $B=P+H\xi$ the relative norm is $P^2-Q\xi^2$. Section 1 of [the missing odd prime argument](missing.md) therefore applies to the valuations, with $F=K_L$. The element $B$ is totally positive. Assume failure, allowing a single prime above the largest prime $q$ of $m$ when $d=m/q$ divides $q-1$ or $q+1$ and $q\nmid Q$.

Test against the real unit
$$
 E_L(x,u)=\zeta_L^{x(1-u)/2}(1-\zeta_L^{xu})/(1-\zeta_L^x)
$$
for odd $x$ and positive odd $u$ coprime to $m$ with $\chi(u)=1$. We can impose the last condition by choosing $u$ modulo four without restricting its unit residue modulo $m$.

**Character correction.** First suppose $m$ has at least two prime factors. The product of the signs of $E_L$ over real embeddings with $\chi(j)=-1$ is positive. For unit $x$ substitute $jx$ for $j$, which selects one character coset. Let $W_j=\zeta_{2L}^j-\zeta_{2L}^{-j}$. The sign comes from $W_{ju}/W_j$. Work on
$$
 G=(\mathbb Z/2L)^\times/\langle L-1\rangle .
$$
Indeed $W_{(L-1)j}=W_j$ and $W_{j+L}=-W_j$ for odd $j$. The map to real embeddings at $L$ has fibers of size two with opposite values. Multiplication by $u$ preserves each character coset, and its permutation sign there equals the product in question, since permuting whole pairs is even. The size of a coset is $\varphi(m)$, and all cycles have length dividing the least common multiple of 2 and the $p-1$ for primes $p\mid m$. As $m$ has at least two odd prime factors, the quotient of the size by the cycle length is even. Hence the sign is positive.

For nonunit $x$, put $t=m/(x,m)$. The unit descends to conductor $4t$. A fiber of real embeddings has even size $\varphi(m)/\varphi(t)$. If the character descends it is constant there. Otherwise half the fiber is negative. This half is even if at least two primes were removed. If only one was removed, $t>1$ and the product is positive by the [full norm identity at conductor $4t$](even-quadratic.md). This argument includes $t=1$ when all primes are removed.

**Reference correction.** Compare $B$ with $H\xi$ against $E_L$ using Hilbert reciprocity. The dyadic comparison holds since $B/(H\xi)\equiv1\bmod4$. The odd reference factors come only from $H$ since $\xi$ is a unit. As in [the even nonsquare proof](even-quadratic.md), their aggregate symbols are trivial by the full norm at $4m$ or the reduced norm at $4m/r$ for a prime $r\mid m$. For composite $m$ these conductors all have nontrivial odd part. The reduced geometric denominator is nonzero because $x$ is odd.

**Prime exception to the sign calculations.** If $m=p$ then $D=p\equiv3\bmod4$. Restrict to $p\nmid x$. No old prime is possible since $p\mid Q$. Each element of $G$ has a unique representative square modulo $p$, since multiplication by $L-1$ negates the residue there. In these representatives the character kernel is the direct product of $\{1,5\}$ modulo 8 and the group of squares modulo $p$ of odd order. Hence the sign on either coset is negative precisely when the representative of $u$ is 5 modulo 8. Since $\chi(u)=1$, quadratic reciprocity gives $(u/p)=(-1)^{(u-1)/2}$. To obtain the representative, multiply by $L-1\equiv3\bmod8$ when $u\equiv3\bmod4$. The sign is therefore negative for $u\equiv5,7\bmod8$ and positive for $1,3$. This is exactly $E_4(x,u)=\pm1$. At $p$ the valuation of $H$ is $(p-1)(v_p(h)+1/2)$, odd, and the reduced unit is $E_4(x,u)$. As $(-1/p)=-1$, the local symbol cancels the character sign. All other odd reference contributions are trivial as before.

## 2. A period of two

For a representative $j=m-2i$ with $0<i<m/2$, $(i,m)=1$, the product of the two embeddings above its real class at level $m$ equals
$$
 \frac{\cos(\pi ixu/m)}{\cos(\pi ix/m)}
 =\frac{E_m(2ix,u)}{E_m(ix,u)}
$$
when $m\nmid x$. The first equality with the fiber product follows by multiplying the two sine quotients, as in [the even nonsquare proof](even-quadratic.md). The second is the double-angle identity. When $m\mid x$ the product is one. Thus writing $T(x,u)$ for the change of the upper-quarter floor bit as in [the missing prime argument](missing.md), the remaining real contribution for $m\nmid x$ is $T(x,u)+T(x/2,u)$, with division modulo $m$. The weights are the negative places of $\xi$, indexed by $\pm2i$ modulo $m$.

At a possible old prime use $qx$ to preserve the local symbol by Frobenius. Both changes at this argument vanish by interval cancellation at $d$, or the real sign is trivial because $m\mid qx$. The other contributions cancel as above. Thus the old symbol is trivial too. We have proved $T(2x,u)=T(x,u)$ for all nonzero residues and unit multipliers.

## 3. Composite level, including multiples of three

Apply the $s=2$ argument in [§4 of the missing prime note](missing.md). We include details where 3 divides $m$. With the notation there,
$$
 f(2y)+f(y)=\delta_{(y,m)},\qquad f(y+1)+f(y)=\delta_{(y(y+1),m)},\qquad\delta_1=0.
$$
For $3\mid g\mid m$ the same choice $y=0\bmod g$, $y=1\bmod m/g$ still makes $y+1,2y+1$ units. Hence $\delta_g=0$.

For coprime $g,h\mid m/3$ choose $y$ zero modulo $g$, $-1$ modulo $h$ and 1 at every remaining prime, including 3. Both successive increments from $2y$ to $2y+2$ vanish since $3\mid2y+1$. Computing the same change using the doubling rule at $y,y+1$ gives $\delta_g+\delta_h+\delta_{gh}=0$.

Thus $f(y+1)+f(y)$ is a sum of contributions $\delta_r$ over primes $r\ge5$ of $m$ for which $y\equiv1\bmod3$ and $r\mid y(y+1)$. For each $r$ this indicator has two jumps of the cumulative sum per period $3r$, at inputs $r,2r-1$ if $r\equiv1\bmod3$ and $r-1,2r$ if $r\equiv2\bmod3$. Choose $y$ equal modulo $3r$ to the largest multiple of three below $r$, and divisible by all other primes of $m$. In the interval $[y,2y)$ precisely one jump of this component occurs, and every other component contributes evenly by complete periods. Thus $f(2y)+f(y)=\delta_r$, but the doubling rule gives zero since $3\mid y$. All bits vanish, giving the same symmetry and contradiction as in the case $3\nmid m$.

## 4. Prime level

Use $I$ and $J=I(1,1)$ from [the square argument](even/all-odd.md). For units $x,u$, the comparison before (B) gives $I(xu,1)-I(x,1)\equiv T(2x,u)$ modulo $2\mathbb Z_{(2)}$. The period just proved makes $I(2x,1)-I(x,1)$ constant. At $x=1$ this is $-2J$ since $I(e,c)=-I(2c,e)$ exactly. By scaling, $I(c,e)+I(e,c)\equiv 2J$. Apply the signed four-term identity at $(y+1,y)$ for $1\le y\le p-2$. This gives
$$
 I(1,y+1)-I(1,y)\equiv2J.
$$
Adding the first three increments gives $I(1,4)\equiv J+6J\equiv-J$, since $4J$ is even. But $I(1,4)=I(1/4,1)$ by scaling, and two applications of the doubling rule give $I(1/4,1)\equiv J$. Hence $2J$ is even. All unit pairs now have the same residue as $J$, so $T(x,u)=0$. This contradicts §§4–5 of the square proof with zero right side in (A).

See [the exact checks](missing-two.py) and [output](missing-two.txt). The [composite doubling obstruction](../lean/FirstPrimes/QuarterTwoThree.lean) is proved in Lean. The arithmetic reduction and prime branch remain written proofs.
