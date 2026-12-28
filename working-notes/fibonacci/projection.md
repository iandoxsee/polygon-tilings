# Projecting the parity obstruction

This is a consequence of equation (1) in the [reciprocity draft](../reciprocity/signs.md) for odd coprime coefficients $P>0,C$ with $P^2+4C>0$. The floor-sum argument below is elementary and independent of its arithmetic derivation.

Let $m=Ms$ be odd with $(M,s)=1$, $(s,6)=1$ and $M>3$. Put
$$
 J_m(u)=\sum_{m/6<j<m/2,\ (j,m)=1}\lfloor ju/m\rfloor\pmod 2,
 \qquad T_e f(u)=f(eu).
$$
On odd units modulo $2M$, the function $u\mapsto J_m(su)$ differs by a constant from
$$
 \prod_{p\mid s}(1+T_p)J_M. \tag{1}
$$
In fact the identity for differences also works without the restriction $(u,M)=1$, for odd $u$ provided $M\nmid u$.

For a proof, the difference of floors $\lfloor ju/M\rfloor-\lfloor j/M\rfloor$ depends modulo two only on $j\bmod M$ up to sign, by oddness of $u$ and nonintegrality of both arguments. If $v$ is coprime to six and $0<x<M/2$, the number of $j$ with $Mv/6<j<Mv/2$ and $j\equiv\pm x\bmod M$ equals the number of integers $l$ with $v/6<l+x/M<5v/6$, by reflection. This equals $4r+[x>M/6]$ for $v=6r+1$ and $4r-[x>M/6]$ for $v=6r-1$. Thus the parity equals $[x>M/6]$. For $J_m(su)-J_m(s)$ remove the nonunits at primes of $s$ by inclusion-exclusion. In the term indexed by $e\mid\operatorname{rad}(s)$ substitute $j=e i$ and apply the count to $v=s/e$ to obtain $J_M(eu)-J_M(e)$. Summing proves (1).

## Consequence for multiples of nine

Write $M=3^b$ with $b\ge2$. Suppose no prime $p\mid s$ satisfies $p\equiv\pm1\pmod M$. Then equation (1) of the reciprocity draft is impossible at $m=Ms$. Consequently its arithmetic argument supplies a primitive prime of odd multiplicity at every $2^a m$, uniformly in both odd coefficients with positive discriminant.

Indeed, $J_M(1)=0$ and $J_M(5)=1$. For the latter, count the integers coprime to 3 in $(M/5,2M/5)$ by subtracting multiples of 3. The parity is one for all four possible residues $3,9,21,27\bmod30$. Also $J_M(-1)=0$ since there are $2\cdot3^{b-2}$ summands. So $J_M$ is an even, nonconstant function on $G=(\mathbb Z/2M)^\times/\{\pm1\}$. If $s=1$, the two values at $-1$ and $5$ already exclude both the zero function and the Legendre bit at 3.

Let $H$ be the order-three kernel of reduction from $G$ to the corresponding group at $M/3$. The sum of the three translates of $J_M$ by $H$ is constant. To check this, let $L=M/3$ and choose odd representatives $h$ of $H$ congruent to 1 modulo $L$. For an odd unit $u$, modulo two,
$$
 \sum_{h\in H}\left(\lfloor jhu/M\rfloor-\lfloor jh/M\rfloor\right)
 =\lfloor ju/L\rfloor-\lfloor j/L\rfloor.
$$
Indeed $h=1,1+2L,1+4L$ and the fractional shifts are $0,1/3,2/3$ in some order after reducing modulo one. The sums of their integer parts on the two sides differ by $2j(u-1)$, even. Summing over $j$ gives zero since the preceding reflection count at $v=3$ is exactly two for every $0<x<L/2$.

If $p\ne\pm1\bmod M$, its class generates a subgroup containing $H$. This follows either by cyclicity or by successively cubing a representative congruent to $1\bmod3$, which increases its valuation of the difference from one by exactly one. Every translate sum $f$ formed from $J_M$ still has constant $H$-sum. If $(1+T_p)f$ is constant, iteration for an odd orbit length makes that constant zero. Then $f$ is fixed by $H$ and equals its own $H$-sum, hence is constant. Removing factors in (1) gives nonconstancy of $J_m(su)$.

Finally if $s>1$, the largest prime $q$ of $m$ lies in $s$ and $m/q^{v_q(m)}$ is divisible by $3^b$. Equation (1) of the reciprocity draft at $h=s$ therefore forces constancy of $J_m(su)$, since every unit modulo $2M$ lifts to a unit modulo $2m$. This contradiction proves the assertion.

The restriction on the outside primes is exact for this particular projection. If some $p\mid s$ is $1$ or $-1$ modulo $M$, then the right side in (1) is zero and the projection is silent.

## A short prime argument for Fibonacci

For an odd prime $p>3$ write $p=Th+\delta$ with $T$ a power of two at least four, $h$ odd, $\delta=\pm1$. Then
$$
 J_p(p+T)+J_p(p+T/2)=1.
$$
Indeed the summands with odd contribution are exactly those with $t=\lfloor Tj/p\rfloor\equiv1,2\bmod4$. Put $L=\lfloor T/6\rfloor$. Every block $L<t<T/2$ has $h$ entries, since $tp/T=th+t\delta/T$. The initial block $t=L$ has
$$
 h-\lfloor (T\bmod6)h/6\rfloor\quad(\delta=1),
 \qquad h-\lceil(T\bmod6)h/6\rceil\quad(\delta=-1).
$$
At $T=4$ only $t=1$ counts. At $T\equiv8\bmod24$ we have $L\equiv1\bmod4$, so an odd number of full blocks contribute, and the partial one has even length. For the last assertion use $h\equiv3,5\bmod6$ if $\delta=1$, or $1,3$ otherwise, since $3\nmid p$. At $T\equiv16\bmod24$ we have $L\equiv2\bmod4$ and an even number of full blocks contribute. The partial block has odd length, by $h\equiv1,3\bmod6$ if $\delta=1$, or $3,5$ otherwise.

Thus $J_p$ is nonconstant. Also $J_p(-1)=0$ by counting the terms (there are $2k$ for $p=6k\pm1$). If $J_p=\chi_p$, the latter test forces $p\equiv1\bmod4$ and the former makes 2 a nonsquare. Hence $p\equiv5\bmod8$.

Take Fibonacci and $m=p^e$ or $3p^e$, $p\ge7$, $e\ge1$. By the reciprocity draft §§4–5, failure would force $J_p=\chi_p$. The original order test then requires $2^a d\mid p\pm1$ and $p\mid F_{2^a d}$, where $d=1$ or $3$. Thus $a\le2$ and $p\mid F_{12}=144$, impossible. This argument uses only §§1–4 and the one-factor-of-three reduction in §5 of the reciprocity draft.

## A second family from projection

Suppose $9\nmid m$, and the largest prime $q$ of $m$ is $2r+1$ for an odd prime $r$. Reduce as before to the squarefree product $qs$ of primes of $m$ larger than three. At $h=s$ projection onto $q$ gives $J_{qs}(su)$, an even function of $u$ since $J_q$ is even. It cannot have differences given by $\chi_q$, which is odd at $-1$. It cannot be constant either. Indeed every $p\mid s$ gives a nonidentity element of $(\mathbb Z/2q)^\times/\{\pm1\}$, since $1<p<q-1$. As the group has odd prime order, each such element generates it. If $(1+T_p)f$ is constant, summing around the orbit forces that constant zero, then $f$ is itself constant. Now apply (1) of this note and nonconstancy of $J_q$. This proves the primitive odd-multiplicity assertion uniformly for odd coefficients with positive discriminant in this family.

For arbitrary $q\equiv5\bmod8$ and $s>1$ the same projection at least rules out $\epsilon=1$. The sum over the sign classes modulo $2q$ of (1) of this note vanishes since there is at least one factor, and the unknown constant term contributes zero since there are an even number of classes. However $\chi_q$ sums to $(q-1)/4$, odd.
