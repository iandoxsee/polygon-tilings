# A single progression gives a larger moving-cutoff range

**Draft for independent review.** In [the moving-cutoff lemma](moving-cutoffs.md), write $Z=\log m$, $z=\log Z$. We allow
$$
 1\le w\le\frac{1}{100}\sqrt{Z/z},\qquad
 \eta=\exp(-\sqrt{Zz}),\qquad B=Z^5 .
$$
Let $m$ be sufficiently large and odd. Suppose every prime with square dividing $m$ is larger than $B^w$. For $0<x<1/2$ let $I_x(j/m)=[\|j/m\|<x]$, where the norm is distance to an integer. If $I_x$ takes both values on units, **every** nonempty binary sum of at most $w$ multiplicative translates by units distinct up to sign is nonconstant on units. For sampling at the least repeated prime of a fixed Lucas sequence, the same result holds **without** the lower bound on repeated primes on reducing the constant $1/100$ by a fixed factor depending only on the sequence.

A direct use of short shifts counts all collisions before imposing residue conditions. We can instead count collisions on the same progression that avoids all short relations. Each newly discovered short relation increases the modulus by a factor of at most $B$.

![A progression isolates the crossing of one coordinate](growing-cutoffs.svg)

For instance at $m=303$, $u=203$ gives $3u=3+2m$. On the progression $j=1\pmod 3$ the translate differs from the first coordinate by $2/3$ modulo one. This one progression keeps the second coordinate safely inside the interval while the first crosses $1/3$.

## 1. A progression selected by restricted lattices

Use [a simultaneous short shift](growing-signs.md#2-a-shift-with-controlled-size) $W$ with $\eta m/2\le W\le\eta m$ and first-coordinate strip $mx-W<j<mx$ when $\min(x,1/2-x)>\sqrt\eta$. Normalize the coordinate achieving the largest absolute shift $W$ to be the identity, taking the sign of the shift so it moves forward. Thus at $j\mapsto j+W$ the first bit flips on this strip. The box argument works since $w\log(3/\eta)<Z$. Begin with $L=1$. For each unprocessed multiplier $u$ use the lattice
$$
 \Lambda_{u,L}=\{(r,s):s\equiv ur\pmod m,\ L\mid r\}.
$$
If any such lattice has a nonzero vector of maximum norm $\le BL$, process this $u$ as follows. Otherwise stop.

Choose the signs so $r,s>0$. Both coordinates are nonzero since $BL<m$. Retain the chosen relation after dividing $r,s,c$ in $ur=s+c m$ by their common gcd. Replace $L$ by the least common multiple of the old $L$ and the reduced $r$. This divides the unreduced first coordinate, so the modulus grows by a factor at most $B$ and remains at most $B^w$. The reduced triple has $(r,c)=1$, since a common divisor of those two divides $s$ too. Its reduced $r$ still divides the final $L$. For the signed shift $W_u$ of multiplier $u$, we have $rW_u=sW$ as integers because $2B^wW<m$. Thus $s\le r$, and this reduced $r$ divides $W$ since $uW-W_u=c m W/r$ is an integer multiple of $m$ and $(c,r)=1$. Consequently $L$ equals the least common multiple of the retained denominators and divides $W$. The process terminates after at most $w-1$ steps, even when a step leaves $L$ unchanged.

## 2. Passing from the covering coordinate to positions

Call the processed coordinates short. If a short coordinate changes at the same time as the first, then $uj/m$ is within $\eta$ of $x$ or $-x$ modulo one. Consequently $\|(s\mp r)x\|\le2B^w\eta$. The case $s=r$ with the plus endpoint is impossible, since $(u-1)j/m$ is nonzero modulo one for unit $j$ and has denominator dividing $r$, so it cannot be within $2\eta$ of zero. All other cases force $x$ within $2B^w\eta$ of a fraction $x_0$ of order $R\le2B^w$. There is at most one such fraction, and $R\ge3$ by the distance from the ends.

If there is no such fraction, there is no short collision. Otherwise put $D=(L,m)$ and $m'=m/D$. As $L\le B^w$ and repeated primes exceed $B^w$, $D$ is odd squarefree with $(m',LD)=1$. Write $1/m=c_1+e/m'$ modulo one with $c_1$ of order $D$ and $e$ inverse to $D$ modulo $m'$. For each short multiplier let $c_u=u c_1$ of order $D$, and $d_u=Ls/r\le L$. Include the identity with $d_1=L$. If $j\equiv t\pmod D$, then
$$
 uj/m\equiv t c_u+d_u z_j,\qquad
 z_j=j E/m',\qquad E=(DL)^{-1}\bmod m'.
$$
Indeed $d_u\equiv uL\pmod{m'}$. This representation is exact.

By the primitive-jump construction of [moving cutoffs](moving-cutoffs.md#interior-limits), choose a unit $t\bmod D$ and $z_0$ of order $L\operatorname{lcm}(D,R)$ so that
$$
 tc_1+L z_0=x_0\pmod1,\qquad
 t c_u+d_u z_0\ne\pm x_0\pmod1
$$
for every other short multiplier. This is the construction there with the opposite endpoint, obtained by changing the sign of the offsets and the covering coordinate. A duplicated pair $(c_1,L)$ would imply $u=1$ modulo $D$ and $m'$, excluded.

We can impose $z_j=z_0+(j/m-x_0)/L$ modulo one by a single progression on $j$. Write
$$
 z_j=\frac{j}{mL}+\frac{\lambda j}{DL},\qquad
 \lambda=(DLE-1)/m'.
$$
Then $\lambda$ is a unit modulo $DL$. Also $DLz_0-Dx_0$ is an integer since $Lz_0-x_0\equiv-tc_1$. Take $j$ in the class $j_0$ modulo $DL$ determined by $\lambda j\equiv DLz_0-Dx_0\pmod{DL}$. Multiplying the desired equality for $z_j$ by $L$ shows $j c_1=t c_1$ modulo one, so this class indeed reduces to $t\bmod D$. Since $D\mid L\mid W$, both endpoints avoid all primes of $m$ dividing the progression modulus.

The short coordinates at $z_0$ have distance at least $1/(LDR)$ from either endpoint modulo one. Passing to $z_j$ costs at most $(1+2B^w)\eta$ and replacing $x_0$ by $x$ costs at most $2B^w\eta$. As $1/(LDR)\gg B^w\eta$, no short coordinate changes on this progression.

If there is no such fraction we can take $j_0=1$. In the rational case the same conclusion holds for **all** $j\equiv j_0\pmod L$. For each retained relation,
$$
 uj/m\equiv (s/r)j/m+c j/r\pmod1 .
$$
Hence $c j/r$ is fixed modulo one already on the larger progression. At the boundary $j/m=x_0$, this affine expression has exactly the value $t c_u+d_u z_0$ of the primitive-jump argument, by the congruence defining $j_0$. Its distance to either endpoint is at least $1/(LDR)$, larger than $10B^w\eta$. The same bound thus works after enlarging the progression. Since $D\mid W$, both endpoints avoid primes of $m$ dividing $L$.

There are $\gg W/(LZ^2)$ admissible positions by [the two-endpoint inclusion-exclusion estimate](growing-signs.md#2-a-shift-with-controlled-size). On this progression possible hits for an unprocessed multiplier lie in a translate of $\Lambda_{u,L}$ in a box of side $2W$ for each boundary. This lattice has determinant $Lm$, and shortest maximum norm $l>BL$ at termination. The elementary count by parallel lines gives
$$
 \#\text{hits} \le (1+4Wl/(Lm))(1+2W/l)
 \le 1+6W/l+8W^2/(Lm)
$$
since $l\le\sqrt{Lm}$ by pigeonholing a square of integer points modulo the lattice. Thus all remaining multipliers together cost
$$
 O(w(1+W/(BL)+W\eta/L))=o(W/(LZ^2)).
$$
This proves the claimed nonconstancy, since some admissible position changes only the first bit.

## 3. Shrinking ends and sampling

If $\min(x,1/2-x)\le\sqrt\eta$, use the same sets of positive units or positive odd units $S$ as in [moving cutoffs](moving-cutoffs.md#shrinking-ends), with bound $K\le2m\sqrt\eta$. A constant parity must be zero since $wK=o(\varphi(m))$. For $K<m^{1/(2w+2)}$ the short-cycle argument there applies without change.

For larger $K$, join two multipliers $b_i,b_j$ of the sets $b_i S,b_j S$ if $b_i/b_j$ has a positive rational representative up to sign with numerator and denominator at most $B$ and coprime to $m$. As $2B^{w+2}<m$, the same rational-cycle argument gives consistent distinct positive rational labels in each component. Choose a maximal label $b_i$ in this ordering. For each incident edge use the reduced ratio $A/C>1$. Choose $u\in S$ with $K/2<u\le K$ coprime to all incident denominators. Then $b_i u\in b_j S$ on such an edge would require $Au=Cv$ for some $v\le K$, since $2BK<m$. If $C>1$ this contradicts coprimality, and otherwise $A\ge2$ makes it impossible.

There are $\gg K/Z$ such choices of $u$ by sieving on the product of $2m$ and the incident denominators, of size at most $2m B^w$. The modulus has $O(Z)$ distinct primes. Their density factor $\prod_{q}(1-1/q)$ is $\gg1/Z$ by comparing the $i$th smallest prime to $i+1$. Thus their reciprocal sum is at most $2z$ for large $m$ by the harmonic bound. Use the odd Bonferroni truncation of inclusion-exclusion at the least odd $s\ge40z$. The discarded density tail is at most
$$
 \sum_{i>s}(2z)^i/i!\ll Z^{-5}
$$
by $i!\ge(i/e)^i$. The floor errors sum to $\exp(O(z^2))=o(K/Z)$ by the bound on $w$. This retains $\gg K/Z$ admissible choices in the upper half, as required. For a non-neighbor with lattice minimum at most $B$, a short congruence $r b_i=s b_j\pmod m$ would at a hit imply $su=\pm rv$. After orienting signs one gets a positive ratio. There is a cancellation detail here. Divide $r,s$ by their gcd and write $u=r' t,v=s' t$ with coprime $r',s'$ up to sign. All three integers are units modulo $m$, so canceling $t$ in the original hit produces an edge, a contradiction. The remaining multipliers cost $O(w(1+K/B+K^2/m))$ choices by the lattice bound. Thus a unique hit exists.

The comparisons hold since $B^{w+2}=m^{o(1)}$ and $w/Z^5=o(1/Z)$.

For sampling let $p$ be the least repeated prime and $\kappa\ge1$ the fixed logarithmic lower-bound exponent for $\rho$ from [the fixed-sequence argument](reflected-grids.md#5-returning-to-a-fixed-lucas-sequence). Take $w\le \sqrt{Z/z}/(100(1+\kappa))$. When $p>B^w$ use the abstract argument. Otherwise for $0<|j|\le 2 B^w$ we have
$$
 \|jp\rho\|\gg (|j|p)^{-\kappa}\gg \exp(-\sqrt{Zz}/10),
$$
so there are neither shrinking ends nor short coincidences. In this case take the unrestricted strip with ordinary short bound $B$, exactly as in [growing signs](growing-signs.md). No assumption on repeated primes is needed in that step.

For the complex-root family $Q\equiv2\pmod4$, let $N$ be odd and $p$ its least repeated prime, with $d$ as in [the sparse test](sparse-signatures.md). The resulting sufficient condition at $m=N/p$ for $n=N$ or $2N$ is $d(m)\le c\sqrt{\log m/\log\log m}$ with a sufficiently small sequence-dependent constant. It also applies to any nonempty parity relation of that length among distinct translates obtained by self-pairing. The grid argument and the separate prime-power and squarefree arguments are unchanged.

Run `python3 -B audit_progressive.py` and compare [the saved output](audit_progressive.txt). It checks 1,242 progression selections including 837 with several short relations. For all retained relations the boundary phases agree after the enlargement to modulus $L$. These small checks concern the congruences and the selection algorithm alone.

Ian Doxsee used Astra 6.3 extensively. This is a paper argument subject to independent review.
