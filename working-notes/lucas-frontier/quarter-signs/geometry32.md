# Bracketing an interior label with four multipliers

[Angular test and local proof](geometry31.md) · [Lean reduction](Geo32.lean)

**Paper theorem.** At every sufficiently large index $n$, all admissible nonreal failures are confined to a computable union of at most $n^{1/2+o(1)}$ cuts of total angular length $n^{-1/2+o(1)}$ or less, with every coefficient row and returning-prime correction included. Here the angle is $x=\pi^{-1}\arccos(|P|/(2\sqrt Q))$ in $(0,1/2)$. The old exponents were $2/3$ and $-1/3$. The set being bounded is the actual sign-test output of [geometry31.py](geometry31.py), before checking if a cut contains any arithmetical failure.

For $1\le |P|\le 2H$, $1\le Q\le H^2$, the fraction of admissible nonreal pairs failing at $n$ is at most
$$
 n^{o(1)}\min\{n^{-1/2}(1+n/H^2),\ n^{-1/4}+n^{1/2}/H^3\}.
$$
In particular it goes to zero uniformly for $H\ge n^{1/6+\delta}$ at every fixed $\delta>0$, improving the exponent $2/9$. No ABC input is used. A single pair in a surviving cut can still escape this proof.

## Why the old loss can be avoided

Write a cut by its first unpassed unit label $a$ with $0<a<n/2$ and $(a,n)=1$. The last cut costs one extra. Work within a single coefficient row and correction $t$, allowing every returning trace. By [the local sign comparison](geometry31.md#an-explicit-list-of-possible-cuts), for two retained starts $a<b$ the product over unit labels $a\le i<b$ of the signs of $\sin(\pi ri/n)$ is **the same** at $r$ and $r+\Delta$ whenever both are $1\bmod24$ and coprime to $n$, and $24M\mid\Delta$. Here $M=1$ without correction and $M=n/\ell^{v_\ell(n)}$ for correction $\ell$, with $M\le\sqrt n+1$ in either case. The number of rows and corrections is absolutely bounded.

The earlier proof isolated the first label and discarded every start where the lattice had a short vector. Such a vector actually describes a rational approximation. It lets us slide a single sine zero through a **chosen interior label**, while a companion multiplier has all signs positive. Sliding just past the label reverses exactly one sign. Both block products had to be positive, giving a contradiction.

## Parameters and exceptional starts

Put
$$
 G=16^{\omega(n)}+1,\quad g=(12,n),\quad K=n/g,\quad
 K_1=n/(12M,n),\quad R=K/K_1.
$$
Thus $K_1\ge\sqrt n/24$, and $R$ is integral. We use the [elementary sieve and lattice lemma](geometry31.md#two-elementary-tools). In $G$ consecutive choices we can avoid two forbidden residues per prime $p\ge5$ dividing $n$, or one per prime including 2 and 3. Set
$$
 D=\left\lfloor\frac{\sqrt n}{10^{17}G^4}\right\rfloor,\qquad
 S=10^4 DG,\qquad Z=10^8G^2,\qquad Q_0=10^{11}G^2.
$$
Assume $D\ge1$, true eventually since $G=n^{o(1)}$. In particular
$$
 1000ZD+4S<K_1,\quad K_1>2000D,\quad
 n/(60000 Z D^2)>G+1,\quad S<K.
$$

Discard starts $a$ satisfying
$$
 qa=cK+v,\quad 1\le q\le S,\quad |v|\le S, \qquad
 \big(q\le Q_0\ \text{or}\ q\mid uR\ \text{for some}\ 1\le u\le4\big)
$$
for integers $c,v$. For each fixed $q$, $v$ must be a multiple of $(q,K)$. There are at most $3S/(q,K)$ choices, and each fixes at most $(q,K)$ residues of $a$ modulo $K$. Hence at most
$$
 3gS\left(Q_0+\sum_{u=1}^4\tau(uR)\right)
$$
starts are discarded. This is $n^{1/2+o(1)}$ or less by the divisor bound.

## Every other start is separated at every scale

Suppose $a<b$ are retained with $a$ outside the discarded set and $d=b-a\le D$. We use the actual distance $d$ throughout the construction. If the lattice of $(u,v)$ with $v\equiv au\bmod K$ has no nonzero vector of length at most $10^4 dG$, the [two-multiplier proof](geometry31.md#improving-the-exponent-with-two-multipliers) applies at scale $d$ directly. Its assumptions hold because $K_1>2000d$. This gives a multiplier negative just at $a$ and a companion all positive on the block.

Otherwise take such a short vector. Its first coordinate cannot vanish since $S<K$. Negate to get positive first coordinate and divide the equation $qa=cK+v$ by $\gcd(c,q)$, which divides $v$. We obtain
$$
 (c,q)=1,\qquad Q_0<q\le10^4 dG,\qquad |v|\le10^4 dG,
 \qquad q\nmid uR\quad(1\le u\le4).
$$
All four properties apply to the reduced vector by our original discard rule.

### Choose the difference before choosing either multiplier

We seek a multiple $\Delta$ of $24M$ whose two phases $(\Delta/(2n),a\Delta/(2n))$ have lifts
$$
 |X'|\le1/(100d),\qquad 2Z/q\le Y'\le1/5 .
$$
The five points $ja/K_1$ modulo one for $0\le j\le4$ are distinct since $(a,K_1)=1$. Two adjacent points on the circle have distance at most $1/5$. Thus some signed $u$ with $1\le |u|\le4$ admits a lift $y_0=au/K_1-m\in(0,1/5]$. Necessarily
$$
 y_0>1000 Zd/(qK_1).
$$
Otherwise $|ucR-mq|K_1\le1000Zd+4S<K_1$, so $q\mid uR$ by coprimality. Now take $k=\lceil 2Z/(qy_0)\rceil$. If $k>1$ then $ky_0<4Z/q<1/5$. Also $k\le1+K_1/(500d)$, whence we may use $X'=ku/K_1$, $Y'=ky_0$ since $4/K_1+4/(500d)$ is below $1/(100d)$. Here $K_1> 2000d$ follows directly from the displayed choice of $D$. The fractions $12Mt/n$ modulo one run through the grid of step $1/K_1$, giving the desired $\Delta$.

### Choose a residue that places the zero inside the block

Impose
$$
 r=1+24m_0,\qquad cr\equiv-z\pmod{2gq},\qquad Z/10\le z\le Z .
$$
The solvability condition on $z$ is $z\equiv-c\bmod h$ with $h=(24c,2gq)\le 24\cdot 2g\le576$. The interval gives at least $G$ consecutive choices in that progression. At any $p\ge5$ dividing both $q$ and $n$, $p\nmid h$ as $(c,q)=1$. Sieve those choices to avoid $z\equiv 0,c\Delta\bmod p$. Thus $r,r+\Delta$ are both units at these primes. For the chosen $z$, the allowed $r$ form a progression of step
$$
 24\cdot(2gq)/h\le24q
$$
since $2g\mid24$. Every prime $p\ge5$ dividing $n$ but not $q$ misses this step, so keeping $G$ consecutive choices of $r$ is sufficient to impose all remaining coprimality conditions. The primes 2 and 3 are automatic.

Take $X=r/(2n)$ varying in $(1/(50d),1/(25d))$. For the integer offset $j$ the phase of $a+j$ has a lift
$$
 -\frac{z}{2gq}+\frac{vX}{q}+jX = X(j-J(X)),\qquad
 J(X)=\frac{z}{2gqX}-\frac vq .
$$
The initial phase is strictly negative and larger than $-Z/q$. The largest phase through $j=d$ is below $1/25$. At the companion $r+\Delta$, add $Y'+jX'$ to each phase. Every resulting phase lies strictly between zero and $1/2$ because $Y'\ge2Z/q$, $X+X'>0$, and $1/25+1/5+1/100<1/2$.

The possible $J(X)$ form the open interval
$$
 \left(\frac{25zd}{2gq}-\frac vq,\frac{50zd}{2gq}-\frac vq\right).
$$
Its length is at least $1000G$ by $q\le10^4dG$. Its lower endpoint is greater than $1$, and its upper endpoint below $d-1$ by $q>Q_0$ and $d\ge q/(10^4G)$. Thus choose an integer $j_*$ with $a+j_*$ a unit label and with both $j_*\pm1$ inside this interval, using the one-residue sieve.

Finally $|J'(X)|\le1250 Z d^2/q$. Each of the target intervals
$$
 (j_*-1/2,j_*-1/4),\qquad (j_*+1/4,j_*+1/2)
$$
has a preimage in $X$ of length at least $q/(5000 Z d^2)$. The progression step in $X$ is at most $12q/n$, giving $G$ consecutive choices in each preimage. Sieve them as above and choose the two multipliers independently. Both must have positive block product by their companions. Their signs differ precisely at $a+j_*$, a contradiction.

## Consequences and verification boundary

Including the last cut, at most
$$
 2+n/D+3gS\left(Q_0+\sum_{u=1}^4\tau(uR)\right)
$$
cuts per row and correction survive. Every cut has length at most $G/n$. Substituting these bounds into the [two counts](geometry31.md#counting-coefficient-pairs), including the common-cut determinant argument there, proves both estimates. The constants were chosen for transparent inequalities, not practical computation. At a given finite index use the original sign test directly.

[Geo32.lean](Geo32.lean) checks the parity change, contradiction and packing bound assuming the two types of multiplier supply and the sign comparison. The multiplier construction, sieve, Hilbert reciprocity and box counting inputs are paper arguments. [GeoPhase32.lean](GeoPhase32.lean) also checks the conversion of integer phase inequalities to the bracketing certificate. In the proof use $C=-2n$ times the initial phase of $a$, $Y=2nY'$ and $s=r+\Delta$. These are integers, with $C>0$ and $Y>C$. For the first choice take $m=j_*$ and for the second $m=j_*+1$. Then $r(m-1)<C\le rm$, $rd<n$ and $Y-C+(s\bmod 2n)d<n$. This supplies the exact hypotheses of the formal implication. Choose the representative of $\Delta$ sufficiently large and positive if needed.

Run [geometry32.py](geometry32.py) with Python and SymPy. It verified 141,179 small modular phase comparisons and generated 600 exact large-index bracketing certificates. The generated tests vary the auxiliary divisor under the size and divisibility assumptions alone, without requiring a returning prime. They check the arithmetic construction directly and are independent of the survival of any cut.

This is a restriction on possible failures at each index separately. It does not give a universal contradiction on the remaining cuts.
