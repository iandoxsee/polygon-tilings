# A sign test at one prime for two prime powers

**Draft for independent review.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$ and $P^2<4Q$. Set $U_0=0$, $U_1=1$, $U_{i+2}=PU_{i+1}-QU_i$. A witness at $n$ is a prime away from the discriminant dividing $U_n$ to odd order and no earlier positive-index term.

Take odd primes $p<q$ with $q\ge7$, integers $a,b\ge1$ with $a+b\ge3$ and $N=p^a q^b$. Let $C_q$ be the space of signs in [the prime-power test](windows.md#1-what-a-missing-witness-would-imply), of codimension $\delta$ over $\mathbb F_2$ in the space of functions on $G_q=(\mathbb Z/q)^\times/\{\pm1\}$. Write $K=\delta+1$ and $T=K(K+1)/2$.

**Claim.** Suppose $\delta=0$ or $q>256 T^2 K^2$. Then each of $N,2N$ has a witness.

**Finite corollary.** The conclusion holds without the deficiency hypothesis for $7\le q\le251$, by §6.

In particular this treats arbitrary exponents when the larger prime is repeated, including a possible returning prime. There is no upper bound on either prime. The sign condition is substantive and we do not know that it holds for all large primes.

**Idea.** Look down to $q$ alone. The signs see only the last block of length $pq$. Under the sign condition, the cutoff must be at an end or the midpoint of that block and the old prime must contribute zero. At precisely those cutoffs, even a small family of tests using a repeated prime produces an impossible symmetry. This argument does not need full signs at a prime power or a composite level.

![Three same-weight columns remain distinct after deleting the zero row](mixed_rigidity.svg)

## 1. A mask with two intervals

Assume failure at $n=N$ or $2N$. The [arithmetic comparison](compression.md#arithmetic-inputs) gives one cutoff $0\le k<N/2$ and at most one odd valuation at a place over $q$, of residue degree one. Let $E$ be the parity of that valuation, zero when absent. If $E=1$, the order argument gives $p^a\mid q\pm1$. In fact $p<(q-1)/2$ in this case. To see this, the [residue argument](two-routes.md#1-which-primes-can-return) gives
$$
 p^a\mid (q-\epsilon)/2,\qquad \epsilon=(-1)^{(q-1)/2}.
$$
Its proof needs only two distinct odd primes in the radical, $n/\operatorname{rad}(n)\ge3$, and odd valuation of the old prime. In brief, the homogeneous cyclotomic factor is $\pm q$ times a square and is 1 modulo 8 by taking one odd and one even 2-adic root. Thus its square class is $\epsilon q$. It evaluates to a nonzero square at primes of $Q$ and of $-\Delta=4Q-P^2$ by the equal-root calculation at the latter. Reciprocity gives $Q,-\Delta$ square modulo $q$. The root ratio is then the square of $\alpha/\sqrt Q$ in the group of order $q-\epsilon$, where $\alpha$ is a root of $X^2-PX+Q$. Its order is divisible by $p^a$. In particular $q=2p\pm1$ is excluded, since then $q-\epsilon$ is $2p\pm2$.

As in [the lower sign equation](windows.md#1-what-a-missing-witness-would-imply), test the units of conductor $q$. The trace of the top cosine vanishes on removing a repeated prime, which still leaves a multiple of $q$. The reference bit therefore vanishes. At $q$ itself the finite bit is $E$ times the Legendre bit, which is also $E$ times the full sum of signs at $q$. The relative degree $\varphi(p^a)q^{b-1}$ is even, so the suffix for $2N$ gives the same equation. In particular, counting positions $\le k$ prime to $pq$ in each opposite pair of residue classes modulo $q$, the resulting vector plus $E\mathbf1$ is in $C_q^\perp$.

Complete blocks cancel by reflection. Fold $k\bmod pq$ by the same reflection to $z=\min(k\bmod pq,pq-1-(k\bmod pq))$. Put
$$
 h=(q-1)/2,\qquad L=\lfloor z/p\rfloor,\qquad D=\min(z\bmod q,q-1-(z\bmod q)).
$$
Both lengths lie in $[0,h]$. With $f_j$ the indicator of $\{\pm1,\ldots,\pm j\}$, the equation becomes
$$
 Y(x)=E+f_D(x)+f_L(p^{-1}x)\in C_q^\perp. \tag{1}
$$
Indeed the first interval counts all positions, and the second removes multiples of $p$.

## 2. Why a small deficiency is enough

We show $Y=0$. This is immediate at full rank. A constant one is impossible because the sign vector for a primitive root has odd weight. Otherwise suppose $Y$ nonconstant. Translation preserves $C_q^\perp$, so among $Y(x/i)$ for $1\le i\le K$ there is a nonempty set $I$ with sum zero. The size bound ensures $K<q$.

Extend $Y$ by zero at zero. At each nonidentity $q$th root $X$ in an algebraic closure of $\mathbb F_2$, geometric summation gives
$$
 \widehat Y(X)=\sum_{x=0}^{q-1}Y(x)X^x
 = E+\frac{X^{-D}+X^{D+1}}{1+X}
     +\frac{X^{-pL}+X^{p(L+1)}}{1+X^p}.
$$
The two added central terms cancel. The relation implies $\sum_{i\in I}\widehat Y(X^i)=0$.

Consider the $q$ multiples of $(1,p,D,pL)$ modulo $q$, represented in $[0,q)^4$. Divide the four axes respectively into $4T,4T,4K,4K$ equal parts. Two points lie in one box by hypothesis. Subtract to get a nonzero multiplier $d\bmod q$ with representatives $u,v,w,z'$ for $d,pd,Dd,pLd$ satisfying
$$
 |u|,|v|<q/(4T),\qquad |w|,|z'|<q/(4K).
$$
Thus $\widehat Y(X^d)$ on these roots is given by the rational function
$$
 R(X)=E+\frac{X^{-w}+X^{w+u}}{1+X^u}
       +\frac{X^{-z'}+X^{z'+v}}{1+X^v}.
$$
It is nonconstant. Otherwise $\widehat Y$ would be constant on the nonidentity roots, so subtracting this constant from its polynomial leaves a multiple of $1+X+\cdots+X^{q-1}$, making $Y$ constant off zero.

Consequently $\sum_{i\in I}R(X^i)$ cannot vanish identically. In the expansion at infinity the highest nonconstant exponent, if positive, occurs for the largest $i$ alone. If negative, it occurs for the smallest $i$ alone. Clear denominators by $\prod_{i\in I}(1+X^{iu})(1+X^{iv})$. The product has exponent range of length at most $T(|u|+|v|)$. Replacing one factor by its numerator extends the interval at each end by at most $K\max(|w|,|z'|)$. Thus the resulting nonzero Laurent polynomial has exponent range of length less than $q$. It vanishes at all the nonidentity roots by (1) and at 1 because at least one denominator factor remains in every term. This contradicts the polynomial root bound.

## 3. Only three cutoffs remain

If $E=0$, equality of the two sets in (1) gives $D=L$. For $0<D<h$ compare sums of squares modulo $q$. The sum over the positive representatives is $D(D+1)(2D+1)/6\ne0$, so $p^2\equiv1\bmod q$, impossible. For $D=L=0$, $z<p<q-1$ gives $z=0$. For $D=L=h$, write $z=ph+t$ with $0\le t\le(p-1)/2$. Its residue modulo $q$ is $(q-p)/2+t$, forcing $z=(pq-1)/2$.

If $E=1$, then $D+L=h$ and $p\{\pm1,\ldots,\pm L\}$ is the ordinary interval $[D+1,q-D-1]$. For $L=0$ we have $z<p<h$, impossible. For $L=h$ the preceding formula for $z\bmod q$ excludes $D=0$. For $L=1$ one needs $p=h$ or $h+1$. Finally if $2\le L<h$, translating $\{\pm1,\ldots,\pm L\}$ by 1 loses exactly two points. Translating the ordinary interval by $p$ would have to lose the same number, but its loss is $\min(p,q-p,2L,q-2L)\ge3$.

We have proved
$$
 E=0,\qquad k\equiv0,-1,\text{ or }(pq-1)/2\pmod{pq}. \tag{2}
$$

## 4. Testing a repeated prime

Suppose $b\ge2$. Write $V=N=\ell M$ with $\ell=q$ and $W=pq=\ell r$ with $r=p$. In particular $W\mid M$. For nonzero residues $t\bmod\ell$ take positive even lifts and use
$$
 R_t=1+tM,\qquad R'_t=2R_t+V.
$$
For a cutoff $0\le c<V$ set $F(c,R)=\sum_{1\le j\le c,\ (j,W)=1}\lfloor Rj/V\rfloor$ modulo two.

* If $c\equiv0,-1\bmod W$, $F(c,R_t)$ is constant in $t$.
* If $c\equiv(W-1)/2\bmod W$, $F(c,R_t)+F(c,R'_t)$ is constant in $t$.

For the first assertion expand
$$
 \lfloor R_t j/V\rfloor=\lfloor tj/\ell\rfloor+
 \sum_{1\le i\le j/M}[tj\equiv-i\bmod\ell].
$$
A missing last multiple of $W$ costs nothing. In each complete block each nonzero residue modulo $\ell$ occurs equally often among units. The base floor has the parity of $tj\bmod\ell$ since $t$ is even. For each crossing the lower boundary $iM$ is aligned with the blocks, so counts are constant.

For the second assertion the doubled slope adds $j$ independently of $t$. Its crossings have $2tj\equiv-i\bmod\ell$ starting at $iM/2$. Even heights cancel with the first slope, and odd heights begin just after a block midpoint because $M/W$ is odd. Through $c$ they therefore cover whole rotated blocks. The paired base floors have symmetric parity under $j\mapsto-j$ since each floor flips parity. They are periodic modulo $\ell$, and their sum over a final half block is fixed because each opposite pair occurs equally often. This proves both assertions.

For the reference $J(V,V;R)$ in [the sign equations](compression.md#1-the-sign-equations), let $H(x)=[2(x\bmod\ell)>\ell]$ and $A(x)=H(x)+H(2x)$ modulo two. Up to bits independent of $t$, the single and paired references respectively are
$$
 \sum_{w\mid W/\ell} H(wt),\qquad
 \sum_{w\mid W/\ell} A(wt/2).
$$
Indeed the terms with $\ell\mid w$ in the original reference are fixed. For the others put $v=V/w$ and $j_0=(-wt\bmod\ell)$. The inverse of $R_t$ modulo $v$ is $1+j_0 M/w$, since $V\mid M^2$. Here $M/w\ge\ell$, so the upper-half bit is $H(-wt)$. The inverse for $R'_t$ is the modular half of this integer, in the upper half exactly when the integer is odd, namely when $j_0$ is even. This is $H(wt/2)$.

Here $r\not\equiv\pm1\bmod\ell$. By (2) the [single-level equality](compression.md#1-the-sign-equations) holds, including when the old valuation is even. The references would therefore require $H(x)+H(rx)$ or $A(x)+A(rx)$ constant. The former would send the lower half to itself or its negative, forcing $r=\pm1\bmod\ell$ by summing its elements. For the latter, $A=0$ exactly on $\{\pm1,\ldots,\pm d\}$ for $d=\lfloor\ell/4\rfloor$ among nonzero classes. Preserving this set forces $r^2=1$ by sums of squares. Interchanging it with its complement requires $\ell=4d+1$. For $\ell>5$, comparison of second and fourth powers then gives both $r^2=-1$ and $r^4=-1$, impossible. The full sums vanish, and the fourth moment on the set is
$$
 d(d+1)(2d+1)(3d^2+3d-1)/15\not\equiv0\bmod\ell
$$
since the last factor is $-25/16$ modulo $\ell$.

## 5. A singleton larger prime

Suppose $b=1$, $a\ge2$. The symmetry test in §4 fails for the repeated prime $p$ when $q\equiv\pm1\bmod p$. Instead compare a slope with its inverse, which works for every residue of $q$. Put $W=pq$, $M=N/W=p^{a-1}$, so $p\mid M$ and $q\nmid M$.

Choose an even positive lift $t$ of a unit modulo $W$ for which $R_t=1+tM$ is a unit modulo $N$. Take an even positive lift $t'$ of
$$
 t'\equiv-t/(1+tM)\pmod W.
$$
Thus $R_{t'}$ is inverse to $R_t$ modulo $N$. At the end cutoffs in (2), the two real bits agree. At the midpoint, the paired real bits agree, pairing with $2R_t+N$ and $2R_{t'}+N$ as in §4.

To prove the first assertion, expand the floor exactly as in §4 with $W$ in place of $\ell$ and with this new $M$. Extend a cutoff $-1\bmod W$ by one nonunit, continuing to write $k$ for the extended endpoint. The base term is independent of the multiplier because each complete block contains all units modulo $W$. At height $i$ we count positions
$$
 iM\le j\le k,\qquad j\equiv-i/t\bmod W.
$$
If $i$ is a nonunit both counts are zero. Otherwise reflection $j\mapsto iM+k-j$ exchanges the two residue classes since $-1/t-1/t'=M\bmod W$. This proves equality at every height.

For the midpoint the paired base term is constant by opposite pairs, again as in §4. Only odd heights $i$ from the doubled slope survive. They count
$$
 (iM+1)/2\le j\le k,\qquad j\equiv-i/(2t)\bmod W.
$$
The two endpoints sum to $iM/2\bmod W$ with modular division by 2, so the same reflection argument applies.

Now add the corresponding references for $t,t'$. The terms at $N/p$ and $N/(pq)$ depend only on $t\bmod q$ since a change of $t$ by $q$ changes $R_t$ by $qM$. At $N/q=pM$ the two offsets $t,t'$ are opposite modulo $p$. Thus the two upper-half bits add to one and the paired bits add to zero, independently of $t$, by the same modular halving calculation as in §4.

For the term at $N$ define
$$
 H_W(z)=[2(z\bmod W)>W],\qquad A_W(z)=H_W(z)+H_W(2z).
$$
The reference bit at $R_t$ is $H_W(t')$ since its inverse is $1+(t'\bmod W)M$ and $M>2$. Pairing adds $1+H_W(t'/2)$. Interchanging $t,t'$ interchanges the two inverse parameters. Consequently, with $f(z)=H_W(z)$ for an end or $f(z)=A_W(z/2)$ for a midpoint,
$$
 f(t)+f(-t')\quad\text{depends only on }t\bmod q. \tag{3}
$$
Indeed negation complements $H_W$ and preserves $A_W$ on units.

Write $F_y(x)=f(\operatorname{CRT}(x,y))$ where the arguments give the residues modulo $p,q$ respectively. Since $-t'\equiv t\bmod p$, (3) says that the columns for $y$ and $y'=y/(1+My)$ coincide up to complementation on all $x\ne0$. These edges connect every nonzero $y$ modulo $q$. In fact inverting the coordinates gives addition of $M$ modulo $q$, a single cycle because $q\nmid M$, with the vertex zero deleted. Thus **every two columns agree up to complementation**.

For an end choose $i=1,2,3$. Compare the columns $y=i$ on the representatives $i+qj$, $0\le j<p$. For a midpoint choose $i=(q-3)/2,(q-1)/2,(q+1)/2$. Compare $y=2i\bmod q$ and reindex the rows by $x/2$. We are now comparing $H_W$ or $A_W$ respectively at $i+qj$.

For the three choices of $i$ the indices $j$ giving a one are the same nonempty proper consecutive interval. Indeed in the first case $0<i/q<1/2$ and the threshold for $j+i/q$ is $p/2$. In the second case $1/4<i/q<3/4$ since $q\ge7$, and the thresholds are $p/4,3p/4$. These fractional parts avoid every threshold change.

Expressing the three columns in the same row coordinate translates this interval by successive steps of $d=q^{-1}\bmod p$ on the $j$-axis. These three translates are distinct since the interval is nonempty and proper and $p$ is prime. Their weights are equal, so every two differ in at least two rows. After the zero row is discarded they are still distinct. Three distinct binary columns cannot all agree up to complementation. This contradicts (3), completing the proof.

## 6. Checks and limits

[Direct checks](audit_mixed_rigidity.py) use the original floors and modular inverses. [Output](audit_mixed_rigidity.txt). Run with Python 3 and SymPy.

~~~sh
python3 -B audit_mixed_rigidity.py | diff - audit_mixed_rigidity.txt
python3 -B check_mixed.py | diff - check_mixed.txt
~~~

The argument for §2 can fail without the sign hypothesis. At $q=29$, $p=17$ and $k=82$ the lower sign projection vanishes despite a cutoff outside (2). This is an obstruction to the projection step alone.

**Why the finite corollary follows.** For each $7\le q\le251$ prime, each odd prime $p<q$ and each $k\bmod pq$, the script constructs the projection one position at a time. Each column packs the signs of one position for every translate of a primitive root. Their running sum must be zero when $E=0$ and all ones when $E=1$. It tests the latter whenever $p\mid(q-\epsilon)/2$, which includes all possibilities in §1. No such all-ones sum occurs. The only zero sums outside (2) are at $(p,q)=(17,29)$ with $k=82,410$. Test at conductor 17 instead. The reference trace still vanishes on removing a repeated prime, the relative degree is even, and $E=0$. At both exceptional cutoffs
$$
 \sum_{\substack{1\le j\le k\\(j,493)=1}}
 \big(\lfloor3j/17\rfloor+\lfloor j/17\rfloor\big)\equiv1\bmod2,
$$
contradicting the required zero. Complete blocks cancel at both conductors, so these checks are independent of the exponents. Now apply §§4–5.

A [second calculation](check_mixed.py) forms the two intervals in (1) independently and uses a primitive root found by direct enumeration, with signs evaluated by reduction modulo twice the conductor. Its [output](check_mixed.txt) gives the same single exceptional cutoff up to reflection.

The argument has not been formalized end to end. It depends on the linked arithmetic comparison. Only the finite corollary requires the projection computation. The other checks are illustrative. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, code and checks. No priority claim is made.
