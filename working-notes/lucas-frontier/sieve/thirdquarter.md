# A quarter cutoff is impossible at every product 3s

Let $s\ge5$ be prime, $m=3s$ and $a=\lfloor m/4\rfloor$ or $m-1-\lfloor m/4\rfloor$. The [three-level system](pair_transport.md#1-the-equations) has **no solution**, for any ordinary label or either exceptional sign. The symbolic identities use the upper and $s$ levels. The direct small-prime check uses all three levels, which matters at $s=5$. This result concerns two cutoffs, leaving the general problem open.

The useful feature of these cutoffs is that reflection allows us to take $4a\equiv-3\pmod m$. Then $a=3b$ and $4b\equiv-1\pmod s$. The two shifts $a$ and $b$ are complementary modulo $s$. This puts the upper and lower equations in terms of the same function.

## The four-row contradiction

Write $f(x)=(x\bmod s)\bmod2$, $M(x)=[s<3(x\bmod s)<2s]$. Then $f(3x)=f(x)+M(x)$. Write $(i,k)$ for the unit with coordinates modulo $3,s$. All equations below are modulo two. Put

$$
 A(v)=\sum_j X_j f(vj+a),\qquad J(v)=\sum_j X_j f(vj),\qquad H(u)=A(u-1).
$$

The lower equation is $E_s(k)=H(k)+J(k)+J(1)+A(0)$. Consider

$$
 E_m(1,k)+E_m(1,-k)+E_s(k)+E_s(k/3).
$$

To calculate the upper sum, the terms $(u-1)j+a$ are multiples of 3. After division by 3 their parities of least residues are $f((\pm k-1)j/3+b)=f((1\mp k)j/3+a)$ by $a+b\equiv-1$ and $f(-1-v)=f(v)$. For the other varying term $uj$ its coordinates are $(j,\pm kj)$. Write its representative as $sx+3y$ reduced modulo $3s$, with $x=j/s\bmod 3$ and $y=\pm kj/3\bmod s$. The two parities sum to $M(kj/3)$, since the unreduced sum has odd parity and exactly one reduction occurs outside the middle third for either $x=1$ or $2$. This cancels $J(k)+J(k/3)$. Thus the four rows add to

$$
 H((4-k)/3)+H((4+k)/3)+H(k)+H(k/3). \tag{1}
$$

For ordinary labels put $z=2c/3\bmod s$. By [the column formula](pair_transport.md#2-a-table-with-at-most-p-different-columns), the top two targets sum to $1+M(z/k)$, while the lower two sum to $M(z/k)$. At $k=2$ the four terms of (1) cancel in pairs and the targets sum to one. This proves the ordinary case.

## Why the exceptional signs need more

For either sign, the upper target at $(1,k)$ is $M(2(k^{-1}-1)/3)$ by the column formula with $x=0$. The lower targets sum to $M(2/(3k))$. For nonzero $v$,

$$
 M(v)+M(v-2/3)+M(v+2/3)=1+[v=\pm1/3].
$$

Indeed, if $s=3q+1$, translate the interval $[q+1,2q]$ by $\pm(q+1)$. Its three copies cover all nonzero residues once except $q,2q+1$. If $s=3q+2$, translate $[q+1,2q+1]$ by $\pm q$. They cover every nonzero residue once except $q+1,2q+1$, each covered twice.

Set $g(t)=H(2t/3)$. Using (1) at $k=2t$ gives

$$
 g(2-t)+g(2+t)+g(3t)+g(t)=1+[t=\pm1]. \tag{D}
$$

Here and below $t\ne0$. From the lower equations at opposite units,

$$
 g(-t)=g(t)+d,\qquad d=1+\sum_j X_j.
$$

We need one more identity. For $4a\equiv-3\pmod s$,

$$
 f(u+a)+f(-u+a)=f(2u)+f(4u).
$$

Both sides are the indicator that the smaller of $u\bmod s$ and $-u\bmod s$ exceeds $\lfloor s/4\rfloor$. On the left one may replace $a$ by $-1-a$ to take $a=\lfloor s/4\rfloor\bmod s$, then check whether addition or subtraction wraps. On the right use $f(2u)=[2(u\bmod s)>s]$.

Thus $J(2x)+J(4x)=H(1+x)+H(1-x)$. Add the lower equations at $2x,4x$ and set $x=2t/3$ to obtain

$$
 g(3/2-t)+g(3/2+t)+g(2t)+g(4t)
 = f(1/(2t))+f(1/(4t)). \tag{V}
$$

At $t=1/2$ the left side vanishes. Since $f(1)=1$, this forces $s\equiv1\pmod4$.

## Five finite identities with no upper bound on s

For $s>132$, add (D) and (V) over the indicated arguments $t=j/12$ in each row.

| Indices for (D) | Indices for (V) |
|---|---|
| 6, 24 | 12, 18 |
| 2, 10, 16, 18, 30, 40, 96 | 4, 8, 16, 24, 36, 72 |
| 2, 3, 9, 10, 16, 40 | 3, 4, 8, 15, 16, 30 |
| 3, 9, 18, 36, 48, 72 | 3, 12, 15, 24, 36, 54 |
| 9, 18, 21, 30, 120 | 3, 15, 24, 27, 30, 36, 45, 90 |

These combinations were found by binary elimination on the formal values $g(j/12)$. To check them, multiply the arguments of $g$ by 12 and replace negative indices by their absolute values. In each row every index occurs evenly and the number of sign changes is even. The negative indices have magnitude less than $s$, so the correction $d$ applies. On the right of (D) only $j=12$ can give zero.

Each remaining bit on the right of (V) has the form $f(n/r)$ for a positive reduced fraction $n/r$ with $n<s$. It is the parity of $(n+ws)/r$ where $w=(-n/s)\bmod r$. It therefore depends only on $s\bmod 2r$. After cancellation all these moduli divide 1440. Of the 192 unit classes modulo 1440 congruent to 1 modulo 4, the successive rows leave 96, 48, 24, 12 and finally zero.

The [certificate](thirdquarter.py) checks these cancellations and counts, and checks the 30 primes from 5 through 131 by direct elimination in the original equations at both cutoffs. Run from this directory with Python 3.10 or newer.

~~~sh
python3 -B thirdquarter.py
~~~

The finite step here is checked by Python. The argument concerns the linear system. The arithmetic implication from a missing Lucas witness remains a separate draft.

## An independent calculation with the original floors

The [second certificate](audit_quarter.py) addresses the remaining exceptional signs for $s\equiv1\pmod4$ directly. It works without the auxiliary function $g$. For $s>100$ each of its six lines specifies a sum of rows. A label $i:k$ with $i=1,2$ means an upper row $u\equiv i\bmod3,\ u\equiv k\bmod s$ with $k$ rational. A label $0:k$ means the lower row at $s$.

To see why a finite check proves a row identity for arbitrarily large $s$, use $a=3(s-1)/4$, write $j=36y+sx$ modulo $3s$ with $x=1,2$, $1\le y<s$, and put $t=y/s$. Every unit occurs. Write $F(z)=\lfloor z\rfloor$. For an upper row the bit is

$$
 F(12(k-1)t+(i-1)x/3+1/4)+F(12kt+ix/3)+F(12t+x/3).
$$

For a lower row it is

$$
 F(36(k-1)t+3/4)+F(36kt)+F(36t).
$$

Indeed $12k$ is integral, so these substitutions for $uj$ and $j$ differ from the given representatives by whole multiples of the modulus, which cancel in pairs. Replacing $a$ by $3s/4$ inside either floor changes neither floor because the increment is less than one before division.

The program checks the right limit at zero and the parity of all interior jumps of these sums by exact rational arithmetic. No sampled $y/s$ is a jump. The possible denominators of a jump divide 12 times a nonzero absolute slope, whose prime factors are below 100. The slope-zero terms are constant.

For a target bit with rational argument $n/d$ modulo $s$ or $3s$, its representative has the form $(n+ws)/d$. At the upper modulus one also specifies the residue modulo 3. Thus $w$ is determined modulo $d$ or $3d$ respectively by the residue of $s$ modulo $3d$. Choose it so the representative is in range. Since $s>2|n|$, the sign of the comparison with the halfway point is fixed by this same congruence, including when the leading terms tie. The numerator bound follows here from the displayed rational labels, with $k=N/D$ giving inverse arguments $\pm(D-N)/N$ and $D/(3N)$, and the reference $1/3$. For these six sums a common period is 30240. The use of a composite test representative in the code is legitimate because only the specified rational denominators are inverted.

For either sign the numbers of surviving classes are $3456,1728,864,288,144,48,0$. Direct elimination covers the remaining primes $s\le100$ congruent to 1 modulo 4. The special case $s=5$ shows why the level at 3 matters. Dropping it allows the two exceptional signs at $a=3$.

~~~sh
python3 -B audit_quarter.py
~~~

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, writing and checks. Draft for review.
