# Two slopes and a forced divisor

**Draft for review.** We address the last interval test of [the two-prime argument](comparable.md). A short congruence recovered from the length of a clipped line segment would force the larger prime to be composite. This gives a result even when the ratio of the primes exceeds every prescribed power of the smaller prime.

Let $5\le p<q$ be primes with $q\not\equiv\pm1\pmod p$. In the units modulo $pq$ up to simultaneous sign take the set represented by
$$
 0<x<K,\quad p\nmid x,\qquad K=eLp<q,\qquad L\ge1.
$$
For $e=1$ use all such integers, for $e=2$ use only odd ones. Put $H=\lfloor q/K\rfloor$. **If**
$$
                    p>150(H+1),
$$
**some multiplicative translate has odd overlap with this set.** Thus an all-even mask of either type in the linked reduction must have $K<q/(p/150-1)$ when $p>150$. This excludes long masks, leaving shorter masks open. It imposes no size bound on $L$.

![Three clipped lines test the same small divisor](clipped.svg)

## 1. What an even overlap would say

Suppose all overlaps are even. Choose coprime positive $h,g\le 2H$ with
$$
 |h-g|\le H,\qquad H<h+g\le (1+e)H,
$$
requiring opposite parity if $e=2$. Choose a multiplier $u=h/g$ modulo $q$, and $u=(h-q/a)/g$ modulo $p$, for any $a\ne0,q/h$ modulo $p$. The denominators and $h$ are units since both are at most $2H<p$. Use signed representatives $x,y$ in $(-K,K)$ for a hit $[ux]=[y]$, with $ux=y$ modulo $pq$. Then $hx-gy=zq$ for some integer $z$. We have $|z|<1+e$, $z=0$ is excluded modulo $p$, and for $e=2$ the integer $z$ is odd. Thus exactly one simultaneous choice of sign gives
$$
                         hx-gy=q.
$$
For that choice, $x=a$ modulo $p$. Conversely any such solution with $x=a$ modulo $p$ (and both coordinates odd for $e=2$) counts once. The exclusions on $a$ ensure both coordinates are units.

Set $i=K-x$ and $j=K+y$. Then
$$
 hi+gj=D=(h+g)K-q>0,\qquad i,j>0.
$$
The upper bounds $i,j<2K$ hold automatically because $|h-g|K<q$. All integer solutions without positivity form a progression of step $(g,-h)$. For the odd list exactly alternate solutions have both coordinates odd since $h,g$ have different parity and $D$ is odd. Thus the allowed $i$ form one progression of step $eg$ cut by the open interval $(0,D/h)$.

If $N$ counts this progression before removing the two forbidden classes, then
$$
                      |N-D/(egh)|\le1.
$$
Successive blocks of $p$ terms visit each class once. All but two classes have even counts. So $N$ is within two of a multiple of $2p$, by considering the last incomplete block after deleting complete blocks of $2p$ terms. Hence for some integer $b$,
$$
      |(h+g)K-q-2peghb|\le3egh.
$$
Let $\delta$ be the centered residue of $q$ modulo $p$ and $A=(q-\delta)/p$. For $g=1$, the bound $3eh<p/2$ forces the quantity inside the absolute values to be $-\delta$. Thus
$$
                     (h+1)eL\equiv A\pmod{2eh}\qquad(g=1). \tag{1}
$$
Taking $h=H$ or $H+1$ to satisfy the parity condition gives $|\delta|\le6(H+1)$. For general pairs the integer
$$
 E=(h+g)eL-A-2eghb
$$
satisfies $|E|\le (3egh+6(H+1))/p<\min(g,h)/8$. Thus the residues $heL-A$ modulo $g$ and $geL-A$ modulo $h$ each have centered magnitude less than one eighth of the respective modulus. We will exploit both constraints.

## 2. The divisor

First $A$ is even. For $e=1$ use $g=1$ and the odd choice of $h$ from $H,H+1$. For $e=2$ use $g=1$ and the even choice. These pairs satisfy the bounds above. Thus $\delta$ is odd.

Now use $g=1$ with $h=H$ for the ordinary list, and $h$ the even choice just made for the odd list. We claim $|\delta|\le h$. Indeed,
$$
                 D/h=2peb-\delta/h.
$$
The admissible positive $i$ are all integers below this threshold or just the odd integers, respectively. Truncating instead at $2peb$ would give even counts for each nonzero residue, including $\pm1$. Here $b\ge0$ since $D>0$ and $|\delta|<p/2$. If $|\delta|>h$, the change of threshold toggles the count in one of the classes $i=\pm1$ modulo $p$ exactly once. The shift is less than $p/2$, and the nearest allowed integer on either side of $2peb$ is at distance one. Hence that class must be forbidden. Since $x=-i$ modulo $p$ this forces $q=\pm h$ modulo $p$, contradicting $|\delta|>h$.

By hypothesis $|\delta|>1$. Let $r$ be an odd prime divisor of $\delta$, so $3\le r\le H$ (if $h=H+1$ it is even). We can now use pairs with first entry $r$ and second entries covering every nonzero residue modulo $r$.

* For $e=1$, choose the second entries in $[H-r+1,H]$, which covers all residues modulo $r$.
* For $e=2$, use the even entries of $[H-r+1,H+r]$, again covering all residues.

If $r\nmid L$, the residues $geL-A$ modulo $r$ fill all but one position, impossible inside $(-r/8,r/8)$ since $r\ge3$. Hence $r\mid L$.

## 3. Recovering the exact congruence

Take $g=H$ for the ordinary list and the even member of $H,H+1$ for the odd list. Every $1\le h<g$ coprime to $g$ gives a permitted pair. We first prove $g\mid2eL$. Set $d=g/\gcd(g,eL)$. As $h$ varies the fractions $heL/g$ modulo one cover the reduced fractions of denominator $d$ by surjectivity of reduction of units (Chinese remainder theorem). Yet all these points lie in a common open arc of length $1/4$ centered at $A/g$.

For $d>2$ this is impossible. The mean of $\exp(2\pi i j/d)$ over units $j$ has modulus $|\mu(d)|/\varphi(d)\le1/2$ by inclusion-exclusion (only the term for $d\mid j$ survives). But an arc of length $1/4$ on the unit circle, measured in turns, gives a mean with projection onto its center direction greater than $\cos(\pi/4)>1/2$. Thus $d\le2$, proving $g\mid2eL$.

Apply the bound on $E$ first with $h=1$. It gives $E=0$, hence $A\equiv eL\pmod g$. If $r\mid g$, this yields $r\mid A$. Otherwise take $h=r$, again a permitted pair. Now $E\equiv(r-1)eL\equiv0\pmod g$ since $r$ is odd. The bound forces $E=0$ again. Reducing modulo $r$ gives $r\mid A$ here too. Therefore $r\mid pA+\delta=q$, impossible since $r<q$.

## 4. Scope and checks

The argument is purely combinatorial. In the notation of [the linked reduction](comparable.md), take $K$ here to be the next multiple of $p$ representing the same open prefix, or twice the number of omitted positions at the far end. The coefficient and smaller-prime assumptions of that reduction still apply. For $p$ fixed this test need not address any interval. Run `python3 audit_clipped.py` for [110 direct overlap checks](audit_clipped.py) using the selected multipliers. No end-to-end Lean verification or priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted in the proof and checks.
