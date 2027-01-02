# Independent audit of the spectral arguments

This note checks applications of OpenAI's [EMW](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf) and [Absolute spectral height inequalities](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf). The papers' main inequalities are inputs. [Audit40.lean](Audit40.lean) proves auxiliary lemmas only.

## Correction to the degree-12 calculation

I compared the displayed equations in the PDF itself against the [previous draft](spectral39.md). In EMW p.16 (3.6) the factor $R$ multiplies **all** terms on the right, including $2B/f+4B/e+2D_F+4\Theta$. In the limit $4RB/e$ cancels exactly, as stated on p.164. At $f=2$ with scalar frame the correct repeated-mass estimate is
$$
Y C_y\le R(2h_{\rm sp}+\log(b_E/2)+D_0+B+2D_F+4\Theta).
$$
The correction leaves the numerical budget intact. The last three terms including $R$ cost at most $4.05(\log 8+\log 12-4\cdot0.962)<3$ versus the allowed 6. This is **scaledCost** in Lean. The same parenthesis convention is needed in every degree.

**Equal complex moduli.** In the previous notation fix an archimedean embedding $\sigma$. Permute the $F$-conjugate rows by right multiplication of the index $\tau$ by an automorphism $\gamma$ over $B_0$ with $\gamma(z)=\omega z$. In split coordinates the ratios $t_\tau$ are $\sigma\tau(z)$ or their inverses according to the restriction of $\tau$ to $K$. The sign is unchanged under the permutation. Since $\tau$ acts on $K/F$ by identity or conjugation, each class is rotated by the same phase or its inverse. In fact the two inversions cancel when $\tau$ conjugates. **mixedRotation** permits either orientation on disjoint invariant classes. The off-diagonal sum vanishes. Conjugating the embedded rows pairs a ratio $t$ with $1/\bar t$. **diagonals** proves that both diagonal sums equal half the count, including fixed points on the unit circle. Distinct split ratios give rank two and make a zero determinant against any $F$-line impossible. EMW's representative-rounding argument on p.163 then uses the identity frame regardless of the modulus. One must apply Theorem 3.5 and redo the limit, since the setup for Lemma 15.9 stipulates a strict modulus inequality.

**Other checks.** At the good primes the twist has order $m$ upon reduction. If the rank $r$ is old, $r/\gcd(r,k)=m$ and $r\mid n$ imply $\gcd(n/r,m)=1$. The choice of $q\mid n/r$ and the local lifting correction $\nu_v(q)$ in the draft are valid even for $p=q$. The bad-prime depth comparison using exponent 24 works already in the quadratic field before extension. At $p\mid Q$ one needs the Gauss valuation bound for the coefficient lift, as in EMW (15.13), since merely dividing the integral discrepancy by the derivative could lose a quantity of order $k$. Both terms have Gauss valuation $rmV(z)$ as required. At other primes the monic equation for the unit $a$ has coefficients integral over $\mathbb Z_p$, and the derivative loss is $V(P)+V(D)/2$. The estimate for $\log^-|1-a^n|$ uses the constants of [Voutier, p.10, Lemma 7](https://arxiv.org/pdf/1201.6659#page=10). Both uses of an orbit fraction at most $2/\varphi(m)$ are legitimate by conditioning on the image of $a$ of degree at most two. I found no further obstruction in those steps. This audit is short of a formal proof.

## What evenness does and does not give

At odd unramified places a local square $s=p^2u^2$ with $u$ a unit has exactly half its value depth in the first-order coefficient. Use $\xi=p-[p^\flat]$. In the first-order expansion of $s$, the coefficient is
$$2p u^2+p^2 b + e,$$
where $b$ is the integral first-order coefficient of the unramified unit $u^2$ and $e$ accounts for any change of bracket choices. Its valuation is exactly one in units $V(p)=1$ because $V(e)\ge2$ by EMW Definition 2.8. **squareJet** proves the norm identity for this expansion. **unitJet** gives the corresponding depth $m-1$ for exponent $m$ prime to $p$. Thus a uniform local claim $d/c>1/2$ based solely on evenness fails already at a double. A method that needs such an improvement has to change the tested point, exclude exact doubles, or use constraints shared between places.

**Repeated splitting.** For the degree-12 twist the same cyclotomic intersection proof works with $12^j$ in place of 144 at every depth. At most two unresolved labels remain globally at each level. Indeed every ratio of two roots witnessing failure belongs to $\mu_{12^{j+1}}\cap B_0$, whose size is a multiple of 12 with totient at most eight. Its order divides 24, so the two labels agree up to sign. For positive depth $j$ this gives retained height at least $(1-2/12^j)H$ and at most $12+24(j-1)$ terminal good branches, by **atMostTwo** and **salvage**. At depth two one retains $71H/72$. The field for the rotation step must now contain $\zeta_{12^{j+1}m}$ and $a^{1/12^{j+1}}$. Archimedean losses can be bounded over all terminal leaves by the product formula for the factors $1-y$ whose product is $1-X$. Budgets for extra branches and the larger field still have to be charged before using this as a numerical improvement.

## Audit of the quadratic change of variable for nonreal roots

Suppose $a$ is nonreal, $m$ squarefree, $k\ge128$, $X=a^k/\zeta_m$, $r^2=1-X$, $w=(r-1)/(r+1)$ and $z^4=w$. The two marks are $[s+1:i(s-1)]$ for $s=z,iz$. They are nonrational. If one ratio of coordinates were real, equality with its conjugate would imply $|z|=1$, forcing $X=-4w/(w-1)^2$ real. But $X$ is on the unit circle and of infinite order. The projective heights with Euclidean norm at infinity are at most $h(z)+\log2$, since the finite map has integral coefficients and its archimedean operator norm is $\sqrt2$. Also $2h(w)=h([4w:(w-1)^2])$ up to an absolute bounded error. For an explicit upper bound, use $w+w^{-1}=2-4/X$ and $2h(w)\le h(w+w^{-1})+\log2\le h(X)+\log12$. These estimates hold separately for both marks.

**Ramification correction.** Work in the small local field generated by the entries at the place, even if the global field chosen for the spectral assertion is a larger Galois closure. Over $p\mid m$ there can be a tame ramification factor $p-1$ from $\zeta_m$, so it is generally false that the ramification index divides a power of two. The remaining generators $a,i,r,z$ come from at most five quadratic steps. For an integral local ratio $t$ in a finite local field of ramification index $e_v$ over $\mathbb Q_p$, equations (2.2) and Lemma 15.12 of EMW give
$$ V(\partial t)\ge V(t)-1/e_v - V(\mathfrak D_v)\ge V(t)-1-v_p(e_v). $$
Here $\mathfrak D_v$ is the local different. The last inequality follows from the Eisenstein derivative bound after removing the unramified part. For inactive integral $t$, comparison with the integral coefficient lift also yields $V(\partial t)\ge -V(\mathfrak D_v)$. This second bound is essential to get zero cost at unramified inactive places and cost $1/2$ at tame quadratic places.

**Poles.** At $p\mid Q$ write $q=v_p(Q)$. At the pole orientation $V(X)=-kq$ the ratio $a$ lies in $\mathbb Q_p$ by Hensel. We have $V(w-1)=kq/2+V(2)>2V(4)$. Hensel gives a fourth root in $\mathbb Q_p(\zeta_m,r)$, hence every $z$ lies in $\mathbb Q_p(\zeta_m,r,i)$. At 2 the ramification index divides four. At odd primes the index is prime to $p$. There is a $t\in\mu_4$ with $V(z-t)=kq/2-V(2)$. If $t=\pm1$, comparison with the nearest coordinate line costs one further $V(2)$ in the denominator. If $t=\pm i$, the determinant against the nearest diagonal target has a factor $1\pm i$ which cancels the denominator loss. Rotation exchanges the two types. With common contact $c=(kq/2-2V(2))\log p$ the first-order allowance is at least $0.95c$, since $c/\log p\ge62$ and the maximum loss is 3. At $T=2$ the flag costs are 0 and $\frac12\log2$. In the middle regime of Absolute §3.4, with $\lambda=0.95$, the average gain divided by $c$ equals
$$2\sqrt{\lambda(2-\lambda)/2}(1+2^{-1/4})-2>0.6001.$$

**Inactive places.** At $p\nmid2mQD$ the unit $X$ lives in an unramified extension. Even $V(1-X)$ means $r$ is unramified, and odd means at worst tame quadratic ramification. Both $r\pm1$ are units and adjoining fourth roots of $w$ adds no ramification. At the other orientation over $p\mid Q$ take $z$ or its inverse of valuation $kq/4-V(2)/2$. Its first-order coefficient is integral by the local different estimate. The chart denominator is a unit and the coefficient $i$ is unramified for odd $p$ and has defect at most one at 2. At all other bad odd primes the local field is tame, costing at most one each. At 2 the bound $e_v\mid32$ allows defect at most six. These checks address the local inputs. They are independent of the numerical choice of a cutoff.

## Lean checks

With the same Lean environment as [Scale39](scale39.md), run

~~~sh
out40=$(mktemp -d)
lean -o "$out40/Audit40.olean" Audit40.lean
LEAN_PATH="$out40:$LEAN_PATH" leanchecker -v Audit40
~~~

The seven printed results compiled and passed kernel replay in Lean 4.34.1. The local jet lemmas start from the indicated first-order expansions. The rotation lemmas start from the permutations and phase data. Neither the spectral inequality nor its full number-field application is formalized in this file.
