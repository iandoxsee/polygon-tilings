# The odd part of the prime minus one can replace the signature deficit

**Proof draft for independent review.** In [the angle test](angle-lock.md), let $m$ be the odd part of $q-1$. The rank and size hypothesis (1) there can be replaced by
$$
 q>\min\{(8000a^2m)^m,\ (8000a^2m\,\varphi(\operatorname{rad}m))^{\varphi(m)}\}. \tag{1}
$$
All coefficient, index and repeated-factor assumptions remain. This alternative is useful for small $m$. No assertion is made about the infinitude of primes with bounded $m$. It applies to the two-cutoff test, including its extra reference when both coefficients are odd.

For example $q=3\cdot 2^{36}+1$ and $a=3$ satisfy the second bound of (1), while $q=3\cdot 2^{66}+1$ satisfies both bounds. Thus for coprime nonzero $P,Q$ with $Q\equiv2\pmod4$ and $P^2<4Q$, the angle draft gives a witness at $3^i q^e$ and $2\cdot3^i q^e$ for **every $i\ge1,e\ge2$**, with no signature-rank calculation at this $q$. Primality can be certified by Proth's theorem or the elementary order check below.

The idea is to use one projection that is always available. On each orbit of the odd-order subgroup, failure requires even parity. Choose an additive shift that is short in all these multiplicative coordinates at once. Its finite difference can only detect the boundaries of the masks. One moving boundary would produce a strip containing too many points to be cancelled by the other coordinates.

![At 113 the orbit count can miss a pair of opposite classes](orbit-mask.svg)

## 1. Odd orbits

Write $G=\mathbb F_q^\times/\{\pm1\}$ and let $T$ be the subgroup of order $m$ of $\mathbb F_q^\times$, identified with its image in $G$. Let $Y$ belong to the orthogonal complement of the sign space of [the angle draft, §1](angle-lock.md#1-what-is-being-measured). Then
$$
 \sum_{u\in T}Y(ux)=0\quad (x\in\mathbb F_q). \tag{2}
$$
Extend $Y$ by zero at zero. Indeed, take the sign vector for an odd primitive root modulo $q$. It has odd weight by Gauss's lemma. Summing it over $T$ gives a vector constant on the cosets with odd total weight on the quotient. The quotient is cyclic of order a power of two, say $d$. The translates of an odd-weight vector span its entire binary function space, since its polynomial has value one at 1 and is thus invertible modulo $X^d-1=(X+1)^d$. The sign space is closed under translations, so it contains every coset indicator.

We prove that (2) forces $Y=0$ for the mask
$$
 Y(y)=B_{t}(y)+B_{t_0}(y)+E\quad(y\ne0),\qquad
 B_t(y)=\sum_{|j|\le t,\ j\equiv y\bmod q}[(j,a)=1]
$$
over the binary field, where $t\ge0$ is irrational and $6t_0$ is an integer multiple of $q$, with $t_0\ge0$. This is precisely the missing implication of §2 of the angle test at complex roots. The argument allows any positive $a$ prime to $q$ under (1).

Two simple facts will be used. On the real line, view $Y$ as periodic of period $q$ on the integers. On open intervals avoiding the grid $q\mathbb Z/6$ and the two moving cuts $\pm t+q\mathbb Z$, the sampled values are given by a word of period $a$. Indeed the permitted lifts $j=y+iq$ have fixed index sets there, and the coprimality filter has period $a$. At an isolated moving cut the word changes by a single translate of the unit indicator. The grid includes zero, where we prescribed a separate value.

## 2. Short shifts and separated slopes

If $m=1$, (2) suffices. Otherwise put $C=4000$, and let $L$ be the smallest sup norm of a nonzero lattice vector
$$
 (i,j)\in\mathbb Z^2,\qquad j\equiv ui\pmod q
$$
as $u$ varies over $T\setminus\{1\}$. Under the first bound of (1), $L>Cam$. Otherwise $i,j$ realizing this bound are nonzero modulo $q$ and $j^m-i^m$ is divisible by $q$, nonzero since $m$ is odd and $u\ne1$, yet of absolute value at most $2(Cam)^m<q$.

By pigeonholing the $q$ vectors $(ud\bmod q)_{u\in T}$ in $(8000a^2m)^m$ equal boxes and subtracting, choose a nonzero $d$ with all signed representatives $ud$ of absolute value at most $q/(8000a^2m)$. Multiply $d$ by an element of $T$ and change its sign to make its own positive representative the largest absolute value. Set $W=ad$. We have
$$
 L\le d,\qquad W/q\le1/(Cam).
$$
In fact the proof only needs these estimates, the separation $L>Cam$ and the indicated short shift. This permits direct checks with smaller primes.

For $u\in T\setminus\{1\}$ and two real intervals of length at most $R$, the number of integers $i$ in the first interval with $ui\bmod q$ represented in the second is at most
$$
 1+3R/L+2R^2/q. \tag{3}
$$
To see this, take a shortest nonzero vector of the lattice for this particular $u$, of sup norm $l$. We have $L\le l\le\sqrt q$, the upper bound by pigeonholing pairs of integers in $[0,\lfloor\sqrt q\rfloor]^2$ by $j-ui$ modulo $q$. Its determinant against a point of the rectangle ranges over an interval of length at most $2lR$ and is a multiple of $q$ on the lattice. Each determinant value selects one line, containing at most $1+R/l$ lattice points there. Multiplying the two bounds proves (3). The intervals may run past the residue boundary.

**Fewer coordinates.** Suppose instead that the second bound in (1) holds. For $u$ of exact order $e>1$ dividing $m$, the homogeneous factor $\Phi_e(j,i)$ is divisible by $q$ on a short lattice vector. It is nonzero since $e$ is odd and greater than one, and its absolute value is at most $(2L)^{\varphi(e)}$ for a vector realizing $L$. Thus $L>Cam$ as before, by $\varphi(e)\le\varphi(m)$.

For each prime power $p^b$ exactly dividing $m$, take a generator $v$ of the corresponding subgroup. Every power of $v$ is a signed sum of at most $p-1$ members of $1,v,\ldots,v^{\varphi(p^b)-1}$, by the vanishing sum of powers of $v^{p^{b-1}}$. Taking products over all the prime powers, every element of $T$ is a signed sum of at most $B=\varphi(\operatorname{rad}m)$ members of a list of length $\varphi(m)$. Pigeonhole on this list, with $8000a^2m B$ boxes per coordinate. By the triangle inequality all signed representatives of $ud$ have absolute value at most $q/(8000a^2m)$. The previous normalization again applies.

## 3. Every isolated cut is detectable

Suppose a moving cut is farther than $2W$ from every grid point. The opposite cut is then farther than $4W$ from it on the circle, since their midpoint belongs to $q\mathbb Z/2$. On the strip of length $W$ immediately before this cut, $Y(y)+Y(y+W)$ is a translate of the unit word. This strip has irrational endpoints and at least $W/a$ nonzero entries.

For each of the other $m-1$ coordinates $u$, the difference $Y(uy)+Y(uy+uW)$ is supported where $uy$ lies within $W$ of one of eight boundaries modulo $q$, since $uW$ has a representative divisible by $a$ of size at most $W$. By (3) these coordinates cover at most
$$
 8m(1+6W/L+8W^2/q)\le120W/(Ca)<W/a
$$
positions on the strip. This contradicts the difference of (2) at $y$ and $y+W$. Hence both moving cuts are within $2W$ of the grid.

## 4. Close cuts and the final short support

Compare the words on the long intervals between the $2W$ neighborhoods of adjacent grid points. If the words across some grid point $c$ differ, choose the integers in
$$
 c-4W<y\le c-3W .
$$
There are at least $W/a$ nonzero values of $Y(y)+Y(y+6W)$, since the two arguments lie in the adjacent long intervals and the shift preserves residues modulo $a$. For a different coordinate, $uy$ must lie within $8W$ of one of the six grid points to contribute. The same bound (3) gives at most
$$
 6m(1+48W/L+512W^2/q)\le3366 W/(Ca)<W/a
$$
possible positions. This again contradicts (2).

Thus all long intervals have the same word on absolute integer residues modulo $a$. By $q$-periodicity the word is invariant under translation by $q$, so is constant. Every long interval contains a complete period. The constant must be zero, since at most $6m(4W+1)<q$ positions can lie in or map into the neighborhoods under $T$, and $m$ is odd.

Multiply the remaining support by 6 modulo $q$, obtaining a set $B$ in $[-12W,12W]$ with the same orbit parity. If nonempty, let $R$ be the maximum absolute representative in $B$. A nonzero member and a second member in its orbit give $R\ge L$. Also
$$
 |B|\ge R/(6a).
$$
Indeed take a point $y$ of the original support at distance $R/6$ from its nearest grid point $c$. On that side of $c$ there is at most one moving cut in the neighborhood, since the two cuts reflect in zero, and if they are near the same grid point they are on opposite sides. This cut must be farther from $c$ than $y$ is, otherwise the zero word on the adjacent long interval would still hold at $y$. The moving cut is irrational. All integers from $y$ toward $c$ in the same residue modulo $a$, stopping strictly before $c$, therefore belong to the support.

But by even orbit parity every member of $B$ maps back into $B$ under some $u\ne1$ in $T$. Applying (3) to the square of side $2R$ gives
$$
 |B|\le m(1+6R/L+8R^2/q)\le103R/(Ca)<R/(6a).
$$
This contradiction proves $Y=0$.

The remaining argument is exactly [§§3–4 of the angle draft](angle-lock.md#3-reading-the-angle-from-a-periodic-word). This proof bypasses a global rank estimate at the cost of a strong arithmetic restriction on $q-1$. The obstruction is independent of the number of moving prime powers in $D=N/(aq)$. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with research, verification and writing.

## 5. Checks and a false strengthening

The [integer audit](audit_orbits.py) certifies both displayed primes. For $q=3\cdot2^j+1$, with $j=36,66$ respectively, $b=11,5$ gives $b^{(q-1)/2}\equiv-1\pmod q$. Every prime divisor therefore exceeds $2^j$ by the order, which forces primality.

The same script makes 55,629,680 small comparisons at orbit sizes 3, 5 and 7, including proper subgroups of the odd part. The latter only test the abstract geometric implication, since (2) need not hold for a smaller subgroup. There were 3,108 nonzero masks with vanishing orbit sums, showing why a size assumption matters. One example even uses the full odd part. At $q=113$, $m=7$, $a=1$, $t_0=113/6$, $20<t<21$ and $E=0$, the support consists of the opposite pairs 19 and 20. Multiplication by $-7$ has order seven and carries 19 to $-20$. Each orbit has even intersection with the support. This is a counterexample to an unrestricted assertion about (2), without any claim that the full sign test is passed. The computation neither proves the bound nor provides a Lucas counterexample.
