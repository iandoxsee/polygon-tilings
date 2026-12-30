# A growing exponent for the two-prime comparison

**Proof draft for independent review.** Take primes $5\le p<q$ with $q\not\equiv\pm1\bmod p$. Put
$$
 C=C(p)=10^{-4}\log\log p
$$
with natural logarithms. For all sufficiently large $p$, the [two-prime theorem](two-prime-map.md) holds throughout $q\le p^{C(p)}$ under the stated smaller-prime test. Thus for nonzero coprime integers $P,Q$ with $Q\equiv2\bmod4$ there is a prime outside the discriminant first dividing $U_n$ with odd valuation at **every** $n=2^c p^a q^b$, $a,b\ge1$, $c\ge0$. The threshold in this argument is very large. Use the explicit comparisons in the table for numerical examples.

**Stronger interval statement.** Use the [complete strip notation](full-strip.md). For either list $0<x<K=eLp<q$, $p\nmid x$, $L\ge1$, with all positions for $e=1$ and odd positions only for $e=2$, even overlap with every multiplicative translate forces
$$
                 H=\lfloor q/K\rfloor>p^{C(p)}.
$$
This implies the claim above because the [reduction](two-prime-map.md#the-explicit-bound) supplies such a list under failure. The bound controls the ratio even when $q$ itself is arbitrarily large. It leaves larger ratios open.

Assume $H\le p^C$. The [two-slope bound](clipped.md) gives $H\ge p/200$ for large $p$. We use §1 and the elementary progression comparison from §2 of [complete strips](full-strip.md), without its Kloosterman estimate. The idea is to select only moduli with a large power of two. This makes the inverse function polynomial on many long progressions. Several overlapping lines can then be used together by studying where their counts change.

**Uniform estimates.** For $1\le n\le16p^{2C}$ we have $\tau(n)\le p^{0.001}$ for the number of divisors. Primes up to $\sqrt{\log p}$ contribute $O(\sqrt{\log p}\log\log p)$ to $\log\tau(n)$ by bounding each exponent by $\log_2 n$. Larger prime factors counted with multiplicity number at most $2\log(n)/\log\log p$, contributing at most $(4\cdot10^{-4}\log2+o(1))\log p$. Thus $\varphi(n)/n\ge1/\tau(n)$ and $3^{\omega(n)}\le\tau(n)^2\le p^{0.002}$.

## 1. Select the modulus

We need only
$$
                       d\mid L\qquad(1\le d\le p^{1/10}).
$$
Choose $h=d3^b2^a$ in $[5H/4,7H/4]$ with $0\le b\le 2$. Indeed $1,9/8,3/2$ in increasing order have successive ratios at most $4/3$, including the step to 2. The exponent $a$ is large. Put $n=eh=G2^v$ with $G$ odd. Thus $G\le9p^{1/10}$ and $p^{0.8}\le2^v\le4p^C$ for large $p$.

If $h\nmid L$, [§2](full-strip.md#2-complete-strips) gives $p\le |R|\le 3n/2$. We again need (2) there. As $u$ runs from 1 through $|R|/2$ coprime to $n$, the residues $c/u$ modulo $n$, divided by $n$, are equidistributed asymptotically, uniformly for unit $c$. In particular a positive proportion give $1\le g\le H/10$. The exclusions $p\mid u,g$ or $p\mid(q+gu)/h$ cost $O((1+|R|/p)p^{0.001})$ by exactly the [factorization count](full-strip.md#the-inverse-estimate). In detail, for $p\mid u$ there is at most one $g$ per $u$. The integers $t=(q+gu)/h$ lie in an interval of length $O(|R|)$. Exclude $t=0\bmod p$ and, if $p\nmid h$, also $t=q/h\bmod p$ which covers $p\mid g$. If $p\mid h$ then $g$ is already a unit there. Every positive $th-q\le n^2$ gives $p^{0.001}$ or fewer pairs. This is negligible compared with $\gg |R|p^{-0.001}$ eligible units by inclusion-exclusion with error $\le\tau(n)$. The same edge contradiction proves $h\mid L$.

**Equidistribution proof.** Fix a nonzero integer frequency $t$. Choose $l=\lceil 11(C+1)\rceil$ and put $j=\lfloor v/(l+1/2)\rfloor$, $M=G2^j$. Split the units into progressions $u=u_0+Ms$ with $u_0$ coprime to $M$. Each has length $T\gg p^{0.7}$ since $M\ll p^{0.2}$. The phase $tc/u$ modulo $n$ is polynomial in $s$, since
$$
 (u_0+Ms)^{-1}=\sum_{i=0}^l(-Ms)^i u_0^{-1-i}\pmod n.
$$
Indeed $(l+1)j\ge v$ eventually. After division by $n$ its leading coefficient has reduced denominator $D=2^{v-lj-v_2(t)}$ between $p^{1/(3l)}$ and $p^{0.2}$ for large $p$. In fact $v/(2l+1)\le v-lj<v/(2l+1)+l$, $0.8\log_2 p\le v\le C\log_2 p+2$, and $l^2=o(\log p)$. The odd part $G$ of $n$ already divides $M$.

Here is a short Weyl differencing argument to give uniform decay. For a phase polynomial $F$ let $A(F)$ denote the mean of $\exp(2\pi i F(s))$ on the progression parameter interval. Average over shifts from 1 to $D$ and use Cauchy–Schwarz to obtain
$$
 |A(F)|^2\le\mathbb E_{a,b}|A(F(s+a)-F(s+b))|+O(D/T).
$$
The variables $a,b$ are independent uniform shifts. Indeed shifting a sum loses at most $2D$ boundary terms. Iterating $l-1$ times, with Cauchy–Schwarz on the expectations, bounds $|A(F)|^{2^{l-1}}$ by the mean absolute value of the resulting linear phase averages plus $O(2^lD/T)$. The absolute error bound follows since squaring on $[0,1]$ increases errors by at most a factor two. If the original leading coefficient is $c_0/D$, these slopes are
$$
             \frac{c_0l!}D\prod_{i=1}^{l-1}(a_i-b_i).
$$
Each difference is uniform modulo $D$. Since $D$ is a growing power of two, the proportion of integral slopes tends to zero. At least one difference would have to be divisible by $2^{\lceil(v_2(D)-v_2(l!))/(l-1)\rceil}$. Every nonintegral slope gives absolute mean at most $D/T$ by summing complete periods. To check uniformity, the union bound for the exceptional proportion is at most $l\,2^{-\log_2(p)/(4l^2)}$ for large $p$ by the lower bound on $D$ and $v_2(l!)\le l$. This tends to zero even after the $2^{l-1}$th root, since $l^2 2^l=o(\log p)$. The error $O(2^lD/T)$ also does so. These estimates hold for each fixed nonzero frequency as $p$ grows. Averaging and using the Weyl criterion proves the assertion.

## 2. Shift the remainder

Only equation (3) from [the clipped count](full-strip.md#3-a-small-remainder-of-the-prime) is needed here. It follows from counting a progression in an interval, independently of the divisibility result in that proof.

Let $w$ be the odd member of $H,H+1$ for $e=1$, the even member for $e=2$. As in [§3](full-strip.md#3-a-small-remainder-of-the-prime) take $h=w,g=1$, obtaining
$$
 q=pA+\delta,\qquad A=(w+1)eL-2ewb,\qquad |\delta|\le3ew .
$$
For $1\le g\le p^{1/10}$ coprime to $w$ (odd for $e=2$), equation (3) there yields
$$
 E_g=(w+g)eL-A-2ewgb_g,\qquad
 E_g\equiv(g-1)eL\pmod{2ew},\qquad |E_g|\le6ewg/p.
$$
We claim there is $u=O(ew/p)$ congruent to $eL$ modulo $ew$ such that $E_g=(g-1)u$ for all these $g$. For $e=1$ take $u=E_2$, giving the stronger congruence modulo $2ew$ and $|u|\le9ew/p$ by (3). For $e=2$ choose a pair $g,g+2\le p^{1/40}$ both coprime to $w$. Such pairs exist by inclusion-exclusion, with density at least $3^{-\omega(w)}\ge p^{-0.002}$ (local factors $1-2/s$ at odd primes $s\mid w$ and $1/2$ at two) and error at most $3^{\omega(w)}\le p^{0.002}$. Take $u=(E_{g+2}-E_g)/2$. Initially $|u|\ll ew p^{-39/40}$. In either case the claimed identity follows by congruence modulo $2ew$ and size. In the second case take any eligible $g\ge3$ to obtain the improved bound $|u|\le9ew/p$.

Consequently
$$
            q=pA'+\delta',\qquad A'=A-u,\qquad
            1<|\delta'|=|\delta+pu|\le12ew.
$$
The lower bound follows because $\delta'\equiv q\bmod p$ excludes $0,\pm1$. Here $w\mid A'$, and $A'$ is even since $L$ is even and $u$ is even. Every prime $s\le p^{1/10}$ divides both $L,A'$. For $A'$ it remains only to check odd $s\nmid w$, which follows by reducing $E_s=(s-1)u$ modulo $s$. Thus any prime $r\mid\delta'$ exceeds $p^{1/10}$ and differs from $p$, since otherwise $q$ would be divisible by a smaller prime or $p\mid q$.

## 3. Separating a bounded number of lines

![Complete and clipped lines share the same starting edge](smooth.svg)


We give the combinatorial detail that allows the shift in §2 to enlarge the range of $r$. Suppose $h,g$ are coprime positive integers prime to $p$, with
$$
           6H\le h\le 30H,\qquad 2H<g<3H,
$$
and $h$ odd, $g$ even if $e=2$. Here $p>33$ and $q>30H$ since $K\ge p$. Use the same multipliers as in [§1 of complete strips](full-strip.md#1-selecting-one-residue). A hit has exactly one orientation $hx-gy=zq$ with $0<z<(h+g)K/q$, restricted to odd $z$ if $e=2$. The multiplier at $p$ selects $x/z=a$ modulo $p$. The two possible exclusions $a=0,q/h$ are independent of $z$. There are at most 33 lines. The first is complete ($q<(h-g)K$). At least one is clipped ($ (h-g)K<zq<(h+g)K$) since $2gK/q>3$.

Choose integers $X,Y$ with $hX-gY=q$, both odd if $e=2$ (then $X$ is odd and one may adjust $Y$). Each line has parameterization
$$
 x=zX+eg j,\qquad y=zY+eh j .
$$
Writing $t=(a-X)/(eg)$ modulo $p$ gives $j=zt$ modulo $p$. The allowed integers $j$ form a half-open interval $[a_z,b_z)$, with endpoints up to additive $O(1)$
$$
 a_z=\frac{-K-zY}{eh}+O(1),\qquad
 b_z=\min\left(\frac{K-zY}{eh},\frac{K-zX}{eg}\right)+O(1).
$$
Indeed the lower bound always comes from $y>-K$, since $x=(qz+gy)/h>-K$. By the overlap condition, the sum modulo two of the counts of $j=zt\bmod p$ in these intervals is zero except at most two values of $t$.

**Endpoint assertion.** With $D=\operatorname{lcm}(1,\ldots,33)$ and $M=2D^2$, every length $b_z-a_z$ satisfies
$$
                     M(b_z-a_z)\in p\mathbb Z+O(1).             \tag{4}
$$
To prove it take first differences in $t$. Each endpoint $a_z$ contributes modulo two the $z$ points solving $zt=a_z-i\bmod p$, $1\le i\le z$, and likewise $b_z$. This follows by translating the interval by $-z$, including when the two endpoint contributions overlap. The exceptional values contribute at most two pairs of adjacent points. All multiplicities in this combined collection are even.

Place points on the unit circle by dividing the residues by $p$. The contribution of $a_z$ lies, up to $O(1/p)$ in each point, on
$$
             a_z/(zp)+\{0,1/z,\ldots,(z-1)/z\}.
$$
Indeed the lifts of the $z$ consecutive integers to multiples of $z$ use every multiple of $p$ modulo $z$ once. Likewise for the other endpoint.

For a fixed multiple $m$ of $D$, group points if their difference lies within $100/p$ of a multiple of $1/m$, taking transitive closure. Each group lies within $O(1/p)$ of a single translated grid of denominator $m$, since the number of points is bounded. Label points by their nearest grid positions relative to a reference point of the group. For large $p$ this is unambiguous. Exact coincidences still cancel, adjacent exceptional pairs cancel, and each endpoint gives one coset of the subgroup of order $z$ in $\mathbb Z/m$. Thus these subgroup cosets sum to zero over $\mathbb F_2$ in each group.

In any nonempty sum of subgroup cosets that vanishes, the smallest subgroup order $s$ cannot occur just once. To see this, represent each coset of order $z$ by
$$
              T^j (T^m-1)/(T^{m/z}-1)
$$
modulo $T^m-1$. At a root in $\overline{\mathbb F}_2$ of order the odd part of $m/s$, write $V=2^{v_2(m)}$. The numerator has order of vanishing $V$. The denominator has order zero unless the odd part of $z$ divides that of $s$, in which case it has order $V/2^{v_2(z)}$. Thus the term for $s$ has strictly smaller order of vanishing than every term for $z>s$ (and than $V$). It cannot cancel alone.

Use $m=D$ first. Both endpoints at $z=1$ must therefore belong to the same group. Since this line is complete,
$$
          2K/(ehp)\in D^{-1}\mathbb Z+O(1/p).
$$
It follows that every lower endpoint $a_z/(zp)$ is within $O(1/p)$ of $-Y/(ehp)+M^{-1}\mathbb Z$, since $2Dz\mid M$. Regroup using $m=M$, increasing the constant 100 in this second grouping if necessary to include these bounded errors. All lower endpoints now belong to one group. Any other group containing endpoints would have only upper endpoints, each of a different order, contrary to the smallest-order argument. Thus all endpoints are in the same group. This gives (4) by subtracting and multiplying by $z$.

## 4. The final congruence

We will use squarefree products at two scales. For $p^{0.05}\le T\le6H$, put $k=\lceil 20\log T/\log p\rceil$, $x=T^{1/k}$. Then $p^{0.025}\le x\le p^{0.05}$ and $k=O(\log\log p)$. Take $k$ distinct primes in $(x,1.4^{1/k}x)$. There are $\gg x/(k\log x)$ primes to choose from even after excluding $O(\log\log p)$ primes, by the classical prime number theorem in the form $\pi(x)=x/\log x+O(x/\log^2 x)$. Unique factorization and the binomial count give at least
$$
 T\exp[-O((\log\log p)^2)]=T p^{-o(1)}
$$
distinct products in $(T,1.4T)$, each with prime factors below $p^{1/10}$.

Choose an odd squarefree $d$ with all prime factors $\le p^{1/10}$ such that $6H\le h=rd\le30H$. If $r\ge6H$ take $d=1$ by §2. Otherwise put $T=6H/r>1$. For $T<p^{0.05}$ use an odd prime in $[T,5T]$ by Bertrand's postulate. Otherwise use one of the products above. Thus $d\mid L,A'$.

For $g$ take $e$ times any of the products for $T=2H/e$, excluding factors of $d$. All factors are smaller than $r$ and $p$. This gives $H p^{-o(1)}$ squarefree choices in $(2H,3H)$ coprime to $rd$, with the required parity. Hence $g\mid L,A'$.

For each such $g$ choose a clipped line $z$. Its length in the parameter $j$ differs by $O(1)$ from $((h+g)K-zq)/(ehg)$. By (4) for some integer $b$
$$
     M((rd+g)eL-zA')-berdg=O((rdg+|\delta'|)/p).
$$
Divide by $gd$ and reduce modulo $r$. The integer $M z A'/(gd)$ lies within $O(r/p)$ of $M eL/d$ modulo $r$. One fixed $z$ occurs for at least $H p^{-o(1)}$ choices of $g$, hence for at least $r p^{-o(1)}$ distinct residues modulo $r$ since $r\ll H$. If $r\nmid A'$ these give distinct residues on the left, as $r>p^{1/10}$ eventually exceeds $M z$. Only $O(1+r/p)$ fit in that interval. This is impossible. Thus $r\mid A'$ and $r\mid q$, contradicting $r\le24(H+1)<q$.

The [finite checks](audit_smooth.py) test the subgroup calculation to order ten and compare 7,714 line counts with direct overlaps. This argument uses the linked proof drafts. It has no end-to-end Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof.
