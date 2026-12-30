# Which rational cutoffs can one isolate with short unit signatures?

**Proof draft for review.** At the [three interior centers](shifted-centers.md) a known sign vector agrees with the target prefix except for a short interval. Why not build such a vector at every rational point by adding more circular-unit signatures? There is a precise obstruction. Even combining many dilations of the target cannot usually do this with small multipliers.

Write $m$ for an odd squarefree composite and $k=\omega(m)$. Use $G=(\mathbb Z/m)^\times/\{\pm1\}$ with binary sums. For $0<a/d<1/2$ reduced write
$$
 T_{a/d}(x)=[|x|_m<am/d].
$$
The fraction $a/d$ here is a real number. The three reduced fractions with $\varphi(d)=2$ are $1/3,1/4,1/6$.

**Claim.** Take an integer $N$ with $N<m$, and a reduced fraction as above with $\varphi(d)>2$. Choose any nonempty subset $B\subseteq\{1,\ldots,\lfloor N/d\rfloor\}$ of units modulo $m$. Compare
$$
                   \sum_{b\in B}T_{a/d}(bx)
$$
with **any** binary sum of a constant and the following signatures of frequencies at most $N$.

* Sine ratios, whose bits are $\lfloor uy\rfloor+\lfloor vy\rfloor$ with $u,v$ odd positive, at $y=x/m$ with $0<x<m$. The top frequency is $\max(u,v)$.
* Centered cyclotomic factors $z^{-\varphi(h)/2}\Phi_h(z)$ at $z=\exp(2\pi i t y)$ for positive $t$ and $h>2$. The top frequency is $ht$. Allow these bits even when the corresponding element need not be a unit.

They differ at **at least**
$$
                      R=\frac{\varphi(m)}{2N^2}-2^k
$$
positions of $G$. If $R>0$, all the indicated target dilations are linearly independent modulo the span of the permitted signatures. It is the frequency bound that matters. There is no limit on the number of signatures.

![At fifths the two different jumps cannot both be matched](farey-obstruction.svg)

## 1. An uncancelled jump

Regard the words as step functions on $0<y<1$. A signature in the claim has jumps at fractions of reduced denominator at most $N$. Moreover, **at each fixed denominator it jumps at every primitive fraction or at none**. For a floor of frequency $u$ the condition is that the denominator divides $u$. For the cyclotomic factor of frequency $ht$ the condition is that the order of $\exp(2\pi i t y)$ be $h$. The factor is real by reciprocity, with simple zeros at those points. Both conditions depend only on the denominator. The property survives binary addition.

Take $b=\max B$. The target term at $b$ jumps when $by\equiv\pm a/d\bmod1$. At a primitive fraction $y=j/(bd)$ this means $j\equiv\pm a\bmod d$. Reduction of units modulo $bd$ onto units modulo $d$ is surjective by the Chinese remainder theorem. Since $\varphi(d)>2$, some primitive fractions have a jump and some do not. No smaller multiplier can have a jump at this denominator. Thus the difference has a jump at a primitive fraction of denominator $bd$.

Distinct fractions of denominator at most $N$ are separated by at least $1/N^2$ by cross multiplication. On one side of the surviving jump a whole open interval of length $1/(2N^2)$ has difference one. By symmetry one can reflect the jump and interval into the positive half, since $1/2$ is also among the grid fractions. Inclusion-exclusion counts at least $R$ units there. No sample point is a grid fraction because $x/m$ has denominator $m>N$.

## 2. Sharpness of the denominator distinction

For $d=3,4,6$ the corresponding factor at $t=1$ is $2\cos(2\pi y)+c$ with $c=1,0,-1$ respectively. Its sign bit agrees with $T_{1/d}$ up to a constant. The [unit ratio argument](third-cutoff.md#2-a-short-difference-without-dividing-by-three) explains why differences of translates can be used arithmetically. More generally the sign bit of a centered factor with $h=d$, $t=1$ is the sum of **all** primitive thresholds of denominator $d$ on the positive half, up to a constant. The proof shows why an individual threshold cannot simply replace that sum.

## 3. Growing denominators and approximate cutoffs

The comparison still applies to rational multipliers interpreted modulo $m$. Write them all over a common denominator $L$ prime to $m$ and change the variable by $x\mapsto Lx$. Take $N$ to bound the resulting frequencies, including the factor $d$ in each target frequency. For the sine ratios the same change of variable works for translates of the ratio as a whole, using the actual integer frequency of the translating multiplier after clearing denominators. The two resulting floor frequencies can both be even, which does not affect the jump argument.

If a prefix $F$ differs from $T_{a/d}$ on $w$ positions, replacing each target term by $F(bx)$ changes the sum on at most $|B|w$ positions. Hence an exact identity with the permitted signatures requires $|B|w\ge R$. For a cutoff $K$ one may take $w\le|K-am/d|+1$. For instance if $N\le m^{1/2-\eta}$ with $0<\eta<1/2$ fixed, then $R\ge m^{2\eta-o(1)}$ even with unbounded $k$, since $k!\le m$ and $\varphi(m)\ge m/2^k$.

This is a limitation of one way of proving a rational cover. It does not exclude arguments after summing against other words, unit signatures with large frequencies, or other kinds of units. It imposes no restriction on actual Lucas failures. The [finite audit](audit_farey_obstruction.py) checks full spaces of the uniform-jump model on selected grids using a shortest-distance calculation. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics and verification.
