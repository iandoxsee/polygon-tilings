# Three divisors, one vector of position counts

**Proposed computer-assisted theorem.** Take coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$. Put $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime not dividing $P^2-4Q$ that divides $U_n$ to odd order and divides no earlier positive-index term.

Let $N=hq$ be odd and squarefree, with $q$ its largest prime. If $h$ contains **two distinct primes $p,s$ with $21\le ps\le300$**, there is a witness at each of $N$ and $2N$. There is **no upper bound on $h$ or the number of other primes**. For example, $h=21L$ works for every odd squarefree $L$ prime to 21, provided $q$ is the largest prime of the squarefree product $21Lq$.

**Idea.** The [earlier paired test](bridge.md) removed $q$ but still enumerated positions modulo the entire cofactor $h$. Here we retain a small divisor $m$ of $h$. Each divisor $d>1$ of $m$ gives equations on exactly the same counts of positions modulo $m$. Allow those counts to be arbitrary bits. A contradiction now works whatever the omitted primes did to the interval. The omitted primes affect the target only through the residue of their product, with one exceptional formula if none were omitted.

![Three levels must agree on the same twelve bits when the selected primes are 3 and 7](pair_span.svg)

**What would suffice in general?** The system below makes sense for any pair of odd primes. If it were inconsistent for every pair with product at least 21, we could select two primes from any squarefree $h$ with at least two prime factors, except $h=15$ already treated by [the bridge](bridge.md). The [two-prime theorem](transport.md) treats prime $h$. This would finish the corresponding mixed squarefree problem, subject to those drafts. The computation here does not establish this universal assertion. Section 4 gives three restrictions on the cutoff without bounding a prime.

## 1. The common system

Suppose a witness is absent at one index. The [squarefree discriminant argument](sqfree.md) forces $q\equiv e\bmod 2h$ for a sign $e\in\{-1,1\}$. In particular $q>h$. Take any divisor $m>1$ of $h$. Use the following test at each $d>1$ dividing $m$, with $b=h/d$ and $u$ running over units modulo $d$. Write $H_v(z)=[2(z\bmod v)>v]$. All sign calculations take place modulo two.

For an integer $a$ define
$$
 B_{d,u,a}(j)=
 \left\lfloor\frac{(u-1)j+a}{d}\right\rfloor+
 \left\lfloor\frac{uj}d\right\rfloor+
 \left\lfloor\frac jd\right\rfloor+
 \left\lfloor\frac ad\right\rfloor .
$$
It depends only on $a,j,u$ modulo $d$, by adding $d$ to each argument separately. Define
$$
 T_{d,u}=
 \begin{cases}
 \displaystyle\sum_{v\mid d}\big(H_v((bu)^{-1})+H_v(b^{-1})\big),& b>1,\\
 \displaystyle\sum_{v\mid d}H_v(e(u^{-1}-1)),&b=1 .
 \end{cases}
$$
Use inverses modulo $v$ and set the $v=1$ terms to zero.

**Necessary condition.** There are a single residue $a$ modulo $m$ and bits $X_j$ indexed by $j\in(\mathbb Z/m)^\times$ such that
$$
 \sum_{j\in(\mathbb Z/m)^\times} X_j B_{d,u,a}(j)=T_{d,u}
 \qquad\text{for every }d,u. \tag{1}
$$
If $h=mL$ and $L>1$, the right sides only require $L\bmod m$, since $b=(m/d)L$. For $L=1$ the second formula occurs only at the largest level $d=m$.

## 2. Derivation

### Arithmetic and reference

Use the [paired comparison](compression.md#why-the-paired-equation-holds) over the original field of conductor $hq$, now testing
$$
 E_r(\zeta_{dq}) E_r(\zeta_d),\qquad E_r(z)=z^{(1-r)/2}(1-z^r)/(1-z)
$$
with compatible roots, $t=e(u-1)\bmod 2d$ for an odd lift of $u$, and $r=1+tq$. Thus $r$ is odd, prime to $dq$, and $r\equiv u\bmod 2d$. It need not be prime to $b$. The units are constructed at their own levels. At a returning place over $q$ their reductions agree by Frobenius, so that contribution vanishes. A suffix of real signs can be replaced by a prefix. The first unit has full sign zero at the mixed level $dq$ by the [permutation argument](comparison.md), and the second repeats an even number of times.

Project the reference from $hq$ to $dq$. As in the [single divisor calculation](shifts.md#1-project-to-a-single-prime), removing each singleton prime conjugates the lower trace by its inverse, with a minus sign harmless modulo four after multiplication by two. Hence the relative norm of the reference is totally positive and congruent modulo four to the reference conjugated by $b^{-1}$. Projecting the second unit to $d$ gives the same twist since $q\equiv\pm1\bmod d$. Moving the twist to the units uses the automorphism $b$, and $E_r(z^b)=E_{br}(z)/E_b(z)$. The [inverse formula](seven.md#an-existing-inverse-formula) at $dq$ and $d$ cancels the terms with no $q$, leaving
$$
 \sum_{v\mid d}\big(H_{vq}((br)^{-1})+H_{vq}(b^{-1})\big). \tag{2}
$$
This uses squarefreeness. For $b=1$ this is the [bridge target](bridge.md#the-target).

For $b>1$ and $v>1$, let $c=(bu)^{-1}\bmod v$. The least inverse of $br$ modulo $vq$ is $(1+qz)/b$ where $z=e(bc-1)\bmod bv$. Indeed the numerator is divisible by $b$, the quotient is in $(0,vq)$, and it gives the required inverses modulo $v$ and $q$. Its upper-half bit is $[2z>bv]$. Since $b\ge3$ and $1\le c<v$, the shift by one in $bc-1$ cannot change halves. Thus this bit is $H_v(c)$ for $e=1$ and its complement for $e=-1$. The second term of (2) is the same calculation with $u=1$. The two complements cancel. The two terms for $v=1$ are identical. This proves the formula for $T$.

### Why every divisor sees the same vector

Let $k$ be the top cutoff, $0\le k<hq/2$, and put $a=\lfloor k/q\rfloor$, $y=k$ for $e=1$ or $y=(-k-1)\bmod 2h$ for $e=-1$. In the first case reduce $y$ modulo $2h$ too. The real sign sum is
$$
 \sum_{\substack{1\le j\le k\\(j,h)=1}}
 \left(
 \left\lfloor\frac{rj}{dq}\right\rfloor+
 \left\lfloor\frac{j}{dq}\right\rfloor+
 \left\lfloor\frac{rj}{d}\right\rfloor+
 \left\lfloor\frac jd\right\rfloor\right).
$$
The restored positions $j=qi$ have zero combined bit since the sine sign is periodic and even in its argument. Keep the denominator floor at $dq$, which can be nonzero when $d<h$.

Subtract the same expression at $t=0$ throughout the following calculation. This changes nothing and cancels the denominator floors. In $\lfloor(tj+j/q)/d\rfloor$, first replace $j/q$ by $a$. Each crossing $1\le i\le a$ with $tj\equiv-i\bmod d$ must then be removed on $j\le iq$. Equality at $iq$ cannot contribute. It would require $d\mid i$, excluded there by $(j,h)=1$.

The sum before correction is the prefix through $y$ of $B_{d,u,a}$ on positions coprime to $h$. Indeed for $e=1$ this follows by substitution. For $e=-1$ the summand equals $B_{d,u,a}(-j)$ since both $uj$ and $j$ are nonzero modulo $d$. Reflect in a full period of $2h$, whose sum is zero. The position 0 is excluded.

For each correction reduce the endpoint $iq$ modulo $2h$, using the period $h$ twice. As $a<h/2$, this leaves $j=e l$, $1\le l\le i$ up to the harmless endpoint and the excluded zero. The congruence becomes $(u-1)l\equiv-i\bmod d$. At a fixed allowed $l$, equality $i=l$ cannot contribute. Counting $l<i\le a$ gives
$$
 \left\lfloor\frac{(u-1)l+a}{d}\right\rfloor-
 \left\lfloor\frac{ul}{d}\right\rfloor .
$$
Subtracting its value at $u=1$ gives exactly $B_{d,u,a}(l)$ modulo two. Thus the second prefix ends at $a$. Group the positions between $a$ and $y$ (exclude the smaller endpoint and include the larger) by residue modulo $m$. Their counts modulo two give a single vector $X$ for (1).

## 3. Finite linear algebra

For two primes put $m=ps$. There are $(p-1)(s-1)$ bits and $m-4$ equations after omitting $u=1$. The excess equations are useful only if they force an actual inconsistency. For each $0\le a<m$ the [row calculation](pair_span.py) performs binary elimination with all target columns at once. If the left side vanishes on a linear combination of rows but a target sums to one, that target is excluded. Both signs for $L=1$ and every unit residue for $L>1$ are included.

The [second implementation](audit_pair_span.py) instead reduces the target vectors against the column space. It computes (2) directly with an auxiliary $q=2h\pm1$ since the integer inverse formula uses only that congruence. The auxiliary number need not be prime. It separately checks the original two sine signs with actual primes at small levels against the reduced calculation, including the denominator term, and checks the cancellation in (2).

Both implementations give the same four unresolved systems among 1,302,250, all with $m=15$, $L>1$, $L\equiv7,8\bmod15$ and $a\equiv5,9\bmod15$. These are solutions of the relaxed linear system. They need not come from intervals. None occurs for the 52 products in the theorem. [Row output](pair_span.txt) and [column output](audit_pair_span.txt).

**Lean scope.** The [proof map and axiom report](pair-lean.md) cover the entire range above, starting from the paired floor and inverse equations in §2. Lean proves the common counts and both inverse formulas. The finite range uses compiled evaluation. The implication from a missing Lucas witness to the arithmetic equations still needs formalization. The original [kernel check for 21](Pair21.lean) remains available.

**Beyond 300.** The [reflection argument](pair_fold.md) gives an exact reformulation, a Python check through 600 and a separate Lean proof at level 19 when $h/19\equiv\pm3\pmod{19}$. The last proof has no product bound.

For example, if $a\equiv1\bmod3$, the row $d=3,u=2$ vanishes in both unit classes. Its target is one because multiplication by 2 interchanges the two nonzero residues modulo 3. In that case one row suffices, independent of $L$.

~~~sh
python3 -B pair_span.py | diff - pair_span.txt
python3 -B audit_pair_span.py | diff - audit_pair_span.txt
bash verify_pair.sh | diff - pair-lean.txt
cd ../../lean
lake env lean ../lucas-frontier/sieve/Pair21.lean
~~~

## 4. Three forbidden residues at arbitrary primes

Suppose $p$ is any prime properly dividing the odd squarefree $h$. Then
$$
 2a+1\not\equiv0\bmod p,\qquad
 a(a+1)\not\equiv0\bmod p\quad\text{if }p\ge13. \tag{3}
$$
In particular if $h$ is composite then $\gcd(2a+1,h)=1$. This conclusion needs only (1) at $d=m=p$, and no finite check. It does not cover every residue.

Write $c=(h/p)^{-1}\bmod p$, $J(u)=H_p(c/u)$ on nonzero residues. The target is $J(u)+J(1)$, and $J(-u)=1+J(u)$.

**Middle residue.** Assume $a=(p-1)/2\bmod p$. Let $f(x)$ denote the parity of the least residue modulo $p$. Set $G(v)=\sum_j X_j f(vj)$, $M=\sum_j X_j$, and $D(v)=G(2v)+G(v)$, using the prime-level bits. Then $G(-v)=G(v)+M$ for $v\ne0$, $D$ is even and $D(0)=0$. The equation reads
$$
 J(u)+J(1)=D(u-1)+G(u)+G(1).
$$
Indeed adding $(p-1)/2$ to a residue crosses a multiple of $p$ precisely on the upper half, whose bit is $f(2x)$. Also $\lfloor z/p\rfloor\equiv z+f(z)\bmod2$.

Add the equations at $u$ and $-u$. This gives $D(u+1)+D(u-1)=1+M$ for every nonzero $u$. Taking $u=1,3,\ldots,p-2$ yields $D(2i)=i(1+M)$ for $0\le2i<p$. Evenness gives $D(v)=(p-v)(1+M)/2$ for odd $0<v<p$, where the integer division precedes reduction modulo two. Now
$$
 J(2u)+J(u)=D(2u-1)+D(u-1)+D(u)=0.
$$
To check the last equality take $1\le u<p$. The first coefficient of $1+M$ is $|p+1-2u|/2$, the sum of the other two is $(p-1)/2$ for odd $u$ and $(p+1)/2$ for even $u$. Both totals are even. Take $u=c$, giving residues $1$ and $(p+1)/2$ in opposite halves.

**Endpoint residues.** At $a=0$, the left side is $G(u-1)+G(u)+G(1)$. Replacing $u$ by $1-u$ preserves it for $u\ne0,1$. At $a=-1\bmod p$ the same conclusion follows by reflecting $j$ because $B_{p,u,p-1}(j)=B_{p,u,0}(-j)$. Thus $J(u)=J(1-u)=1+J(u-1)$ for $2\le u<p$. The values alternate. In particular $J(2i)$ is constant for $1\le i\le n=(p-1)/2$.

Consequently the map $i\mapsto z/i$ preserves the initial interval $[1,n]$ for one of $z=\pm c/2$. Here is the obstruction to this symmetry. If $z/i$ preserves $[1,L]$ and $dL<p$, then $(z/d)/i$ preserves $[1,\lfloor L/d\rfloor]$. Indeed for $i$ there, both $z/i$ and $z/(di)$ belong to $[1,L]$, and multiplying the latter representative by $d$ cannot wrap. This gives inclusion and injectivity gives equality.

For $p\ge13$, repeatedly use $d=2$ until $3\le L\le5$. At least one halving was used, so $4L<p$. If $L=3$, the choices $d=2,3$ both give a singleton. If $L=4,5$ use $d=3,4$. The current numerator would have to equal both distinct values of $d$ modulo $p$, a contradiction.

This is a research draft for independent review. It relies on the linked arithmetic arguments. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, writing and verification. No priority claim is made.
