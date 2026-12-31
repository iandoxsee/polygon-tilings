# How much earlier terms can hide

**Proof draft for review.** Fix a sequence $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$ with nonzero coprime integers $P,Q$. Let $\alpha,\beta$ be its roots with $\gamma=\alpha/\beta$ of infinite order, $\Delta=P^2-4Q$, and $h=\log\max(|\alpha|,|\beta|)>0$. Both real and complex roots are allowed. Call $n$ a failure when no prime outside $\Delta$ first occurs at $n$ to odd order. [Granville's question, §7](https://arxiv.org/abs/1212.6306) asks for only finitely many failures for each sequence.

**Idea.** The term $U_n$ includes many primes that appeared earlier. At a failure the new part is almost a square, but it may account for a vanishing fraction of the size of $U_n$. We can remove almost all the earlier contributions by dividing out only the directions corresponding to *small* primes of $n$. The resulting integer can be written as a polynomial of comparatively low degree in two large powers, or as the original Lucas term if the filter is empty. An infinite family of failures would force these integers to be exceptionally close to squares in a precise multiplicative sense.

![Removing the contributions from smaller ranks for the index 72720](escape-filter.svg)

The strongest sufficient condition is in [§5](#5-an-exact-gap-and-a-sharper-sufficient-condition). We have not proved the required lower bound. [§4](#4-unconditional-restrictions-from-the-other-side) explains the size of the gap.

## 1. An integer test for every divisor

For positive integers $b$ write $\operatorname{rad} b$ for the product of distinct prime divisors and $\operatorname{sf} b$ for the product of the primes having odd exponent. For example $\operatorname{rad}(12)=6$ while $\operatorname{sf}(12)=3$. For $n>2$ put $C_j=|\Phi_j(\alpha,\beta)|$ for $j>1$, using homogeneous cyclotomic polynomials. Choose **any** $D\mid n$ and set $t=n/D$. Use
$$
 B_D=\begin{cases} |\Phi_D(\alpha^t,\beta^t)|&D>1,\\ |U_n|&D=1.\end{cases}
$$
One can compute this integer without the roots:
$$
 B_D=\prod_{e\mid D}|U_{n/e}|^{\mu(e)}
     =\prod_{\substack{j\mid n,\ j>1\\j/\gcd(j,t)=D}} C_j=C_n L_D.
$$
The first equality is Möbius inversion, since the difference of roots cancels when $D>1$. For the second, a root of unity of order $j$ has order $D$ after raising to $t$ exactly under the displayed condition. Equivalently, the retained $j$ have the full exponent of $n$ at each prime of $D$.

At a failure we have the two simultaneous bounds
$$
 \boxed{\quad \operatorname{sf}(B_D)\mid\operatorname{rad}(n)L_D,\qquad
  \operatorname{rad}(B_D)^2\mid\operatorname{rad}(n)\,B_D L_D .\quad} \tag{1}
$$
Indeed if $\ell\nmid n$ divides $C_n$, then $\ell\nmid Q$, and $\gamma$ has exact order $n$ on reduction because $X^n-1$ is separable. Hence $\ell\nmid\Delta$, the rank is $n$ and the exponent in $C_n$ equals that in $U_n$. Thus $C_n=bz^2$ for $b\mid\operatorname{rad}(n)$. Taking odd exponents in $B_D=bz^2 L_D$ proves the first divisibility. The second follows from $\operatorname{rad}(B_D)^2\mid B_D\operatorname{sf}(B_D)$. The second bound alone needs only absence of a first prime of exponent one, by inspecting the primes of exponent one in $B_D$.

We can even dispense with the correction for the full $U_n$ if $n>|\Delta|$. A prime of exponent one in $U_n$ dividing $C_n$ would either be new or already divide a proper factor of the product for $U_n$. The latter would contribute a second copy. The only possible first occurrence at a discriminant prime is at that prime itself, by the repeated-root formula. This sharper distinction is [checked in Lean](EscapeMass.lean).

## 2. How little we need to remove

For squarefree $D\mid n$ let
$$
 W=t\varphi(D)h,\qquad
 \theta=\frac{\varphi(n)}{t\varphi(D)}=\prod_{p\mid n,\ p\nmid D}(1-1/p).
$$
The retained factors have total degree $t\varphi(D)$, counting degree one for $j=1$ if $D=1$. Thus
$$
 \log L_D\le (1-\theta)W+E_n,\qquad
 \log B_D\le W+E_n,\qquad E_n=2\tau(n^2)\log(2n).
$$
This uses the [elementary cyclotomic upper bound](radical-budget.md#proof) summed over divisors. Explicitly, by the maximum modulus principle bound $\Phi_j$ on the circle of radius $1+1/j$ and use the Möbius product there. Each numerator or reciprocal denominator costs at most $2j$ squared in absolute value, with at most $2^{\omega(j)}$ factors. Homogenize by the larger root. The identity $\sum_{j\mid n}2^{\omega(j)}=\tau(n^2)$ gives the stated error. Since $W\ge h\varphi(n)=n^{1-o(1)}$ for a fixed sequence and $E_n=n^{o(1)}$, the error is negligible. In particular at a failure
$$
 \frac{\log\operatorname{sf}(B_D)}W\le 1-\theta+\frac{E_n+\log n}{W},\qquad
 \frac{\log\operatorname{rad}(B_D)}W\le 1-\frac{\theta}2+\frac{2E_n+\log n}{2W}. \tag{2}
$$

**A subpower degree suffices.** Take the product of the distinct primes of $n$ up to $\log n/(\log\log n)^2$. Then $D=n^{o(1)}$ and $\theta=1-o(1)$ by the [small-prime calculation](escape-global.md#a-choice-of-conductor-for-every-index). Consequently at a late failure $B_D$ is a square times an integer of logarithm $o(W)$, and its radical has logarithm at most $(1/2+o(1))W$. The choice depends only on $n$. Even a fixed positive lower bound for $\log\operatorname{sf}(B_D)/W$ at these inputs would settle eventuality.

**A sharper adjustable version.** Fix any $0<\delta<1$. Form $D$ greedily from the smallest distinct prime divisors of $n$, stopping before its product would exceed $n^\delta$. Then
$$
 \limsup_{n\to\infty}(1-\theta)\log\log n\le\log(1/\delta).             \tag{3}
$$
This is sharp for this degree budget, already on primorials. To prove it, fix $0<\varepsilon<\delta$. If any prime is omitted, the first omitted prime $p$ satisfies $p\ge(\delta-\varepsilon)\log n$ for large $n$, since $\sum_{\ell\le p,\ \ell\ {\rm prime}}\log\ell\sim p$ and $Dp>n^\delta$. We must also account for any unused budget.

Here is an argument covering every size of $p$. Pass to a subsequence on which $p/\log n$ has a limit $a\in[\delta,\infty]$. If it tends to infinity, the omitted reciprocal sum is at most $\log n/(p\log p)=o(1/\log\log n)$. Otherwise $\log D=\delta\log n+o(\log n)$. Omitted primes cost at most $(1-\delta+o(1))\log n$ in total log. The largest possible reciprocal sum for this budget is bounded by using the consecutive primes from $p$ up through $(a+1-\delta+\varepsilon)\log n$, since this initial list already exceeds the budget by the prime number theorem. By partial summation its reciprocal sum is
$$
 \frac{\log((a+1-\delta+\varepsilon)/a)+o(1)}{\log\log n}.
$$
Let $\varepsilon$ decrease to zero, use $a\ge\delta$ and $1-\theta\le\sum_{p'\ \mathrm{omitted}}1/p'$. If no prime is omitted the claim is immediate. For $n$ the product of all primes through $X$, the first omitted prime is asymptotic to $\delta X$ and the reciprocal sum has leading constant $\log(1/\delta)$. Its square bounds the error from replacing that sum by $1-\theta$. No other subset within the budget improves the product, as the smallest primes cost least and remove the largest factors of loss.

## 3. How weak a complementary bound could be

There is a tradeoff. By increasing $D$ we can ask for a much smaller lower bound. Fix $A>0$ and let $D$ be the longest initial product of the distinct primes of $n$ not exceeding $n/(\log n)^A$. Then $t=n/D\ge(\log n)^A$, $D\le \exp(t^{1/A})$. At a failure we claim
$$
 \boxed{\displaystyle
 \frac{\log\operatorname{sf}|\Phi_D(\alpha^t,\beta^t)|}{t\varphi(D)h}
          \ll_{A,P,Q} t^{-1/(A+1)} .}                                      \tag{4}
$$
Use the convention $B_1=|U_t|$ throughout. If any prime is omitted let $p$ be the first. Then $t/p<(\log n)^A$ while $p\ge(\tfrac12+o(1))\log n$ by the same primorial bound as before. In particular $t\le p(3p)^A$. The omitted primes all divide $t$ and are at least $p$, so there are at most $O_A(1)$ of them and their reciprocal sum is $O_A(t^{-1/(A+1)})$. If no prime is omitted, $\theta=1$. Use (2) and $t\le n$ in both cases.

**A sufficient input for a sequence-dependent cutoff.** For example, take $A=3$. It would suffice to prove, for this one fixed pair and some $\epsilon>0$, that for all sufficiently large $t$ and squarefree $D\le\exp(t^{1/3})$,
$$
                 \log\operatorname{sf}(B_D)\ge \varphi(D)t^{3/4+\epsilon}.
$$
One need only treat the pairs $(D,t)$ selected above. The input concerns the parity of exponents in an integer, with no first-occurrence condition. It would still be a strong Diophantine statement. In particular nothing here proves that isolated failures are impossible. An alternative [over cyclotomic fields](escape-global.md) uses a weak form of an abc estimate restricted to certain inputs, with uniform control on the field dependence.

## 4. Unconditional restrictions from the other side

There is already a lower bound, though it is too small in general. From [the three-trace estimate](trace-height.md), for $\varphi(D)\ge6$,
$$
 \log(n h(\gamma))\le 500000\,\varphi(D)\log(2D\operatorname{rad}|Q|)
                     +648\log\operatorname{sf}(B_D).
$$
Here $h(\gamma)=h$ by coprimality. In particular a failure satisfying $\varphi(D)\log(2D)=o(\log n)$ **forces the retained earlier terms to supply odd exponents** unless primes of the index account for the bound. We give a version that removes that last qualification along certain chains.

Let $p$ be a prime, $p\nmid H$, $n=Hp^a$, $a\ge1$, and suppose $p\nmid U_H$, $D=\operatorname{rad}(H)$ and $\varphi(D)\ge6$. Since the full exponents at primes of $H$ are retained,
$$
                      B_D=\prod_{j=0}^a C_{Hp^j}.
$$
In this setting $p$ cannot divide any displayed factor. Indeed $p\mid Q$ would exclude divisibility at every index. Otherwise the reduced ratio would have order $H>1$ even after removing powers of $p$, giving $p\mid U_H$. At any prime $\ell\nmid 2DQ$ of odd valuation in $B_D$, exactly one factor contributes, and $\ell$ is a witness at its index. This follows because $\ell\ne p$, so $\ell\nmid n$ and the reduced order is exact. Put $J_j$ equal to the product of distinct witnesses at $Hp^j$. The three-trace estimate, using its actual product away from $2DQ$, now gives
$$
 648\sum_{j=0}^a\log J_j\ \ge\
 \log(nh)-500000\,\varphi(D)\log(2D\operatorname{rad}|Q|).                \tag{5}
$$
For fixed $H$ the restriction $p\nmid U_H$ holds for every sufficiently large $p$. The contribution from $J_0$ is fixed. This gives an effective lower bound on *all earlier witness products together* if the top level fails.

In fact a version for **arbitrary** $H$, still assuming $p\nmid H U_H$ but with no lower bound on $\varphi(D)$ follows by the same construction as [the large-prime height estimate](free-prime.md#field-discriminant). Put $J_j$ as above and $J_0=1$ if $H=1$. Then
$$
       \log n\ll_{P,Q}\varphi(D)\log(2D)+\sum_{j=0}^a\log J_j.             \tag{6}
$$
To check the degree cost, let $L=\mathbb Q(\gamma,\zeta_D)$ and $z=\gamma^{n/D}-\zeta_D$. Outside the primes over $2DQ\Delta$, any odd valuation of $z$ gives an odd valuation of $\gamma^n-1$ by separability at $D$. The reduced order is $Hp^j$ for some $0\le j\le a$, since its quotient by its gcd with $n/D$ is $D$. The prime $p$ is impossible by $p\nmid U_H$, also for $H=1$ since the discriminant primes were removed. Thus the underlying rational prime is a witness. Crucially there are at most two places of $L$ above each such rational prime contributing to $z$. Above each place of $\mathbb Q(\gamma)$ the equation forces a specified residue for $\zeta_D$ in that residue field. The cyclotomic extension is unramified there, different roots remain distinct and the relative residue degree is one. The sum of the absolute residue degrees is at most two. Consequently
$$
 \log|\operatorname{disc} L(\sqrt z)|\ll_{P,Q}
       \varphi(D)\log(2D)+\sum_{j=0}^a\log J_j .
$$
At primes over $2DQ\Delta$ use the same quadratic discriminant bound as in the linked proof. With $X=\gamma^{\lfloor(n/D)/4\rfloor}$ and $b=\gamma^{(n/D)\bmod4}$ use $Y^2=bX^4-\zeta_D$ over this field. The [quartic height argument](free-prime.md#applying-the-height-theorem) gives (6), absorbing $\log D$ and the bounded small exponents. This argument uses Bérczes, Evertse and Győry, [Theorem 2.2](https://arxiv.org/abs/1301.7168).

**Limits.** The lower bound (6) can be paid entirely by a lower level when $a>1$. Even though (4) and (6) restrict the same phenomenon, the permitted sizes still overlap. At comparable primes $n=pq$, the degree term alone can exceed $\log n$. The formulas identify what a complementary estimate has to improve.

**Status.** [Finite tests](audit_escape_filter.py) check the identities and divisibilities, including genuine failures. The arithmetic bounds and asymptotics are proof drafts. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, audits and writing. No priority claim is intended.
## 5. An exact gap and a sharper sufficient condition

We can improve (4) if the conductor need not be squarefree. Let $p$ be the largest prime dividing $n$, $m=\operatorname{rad}(n)$, $w=n/m$. Make the following choice:
$$
 (D,t)=\begin{cases}
          (m,w)&w\ge p,\\
          (n/p,p)&w<p.
        \end{cases}
$$
Then $t\to\infty$ as $n\to\infty$. In the first case $\log D\le\sum_{\ell\le p,\ \ell\text{ prime}}\log\ell$ and in the second add at most $\log p$. Thus $\log D\le(1+o(1))t$. Along an infinite family of failures $D\to\infty$ as well. Bounded $m$ and bounded cofactors of one moving prime are both excluded by [the effective height argument](free-prime.md).

* If $D=m$ in the first branch, or $p\mid D$ in the second, $B_D=C_n$. For $n>12$ a failure gives $\operatorname{sf}(B_D)\le p$ by [the single-prime lemma](FilteredMass.lean). Here $p\le D$.
* Otherwise $n=Dp$, $p\nmid D$, $B_D=C_n C_D$. Assume $D>2$, as we may along an escaping family. At a failure the only possible odd exponent in $C_n$ belongs to $p$. Indeed at a smaller index prime $\ell$ the reduced order would be divisible by $p$ and divide $\ell\pm1$, impossible for $p>3$. At $p$ itself the reduced order must be $D$, so $p\mid C_D$. Consequently $\operatorname{sf}(B_D)\mid\operatorname{rad}(C_D)$.

In the second bullet there is an exact test. Set $g=p$ if $v_p(C_D)$ is **positive and even**, and $g=1$ otherwise. Divide $\operatorname{sf}(B_D)$ by $g\operatorname{sf}(C_D)$. This ratio is
$$
  \begin{cases}
    J_n/p &v_p(C_D)\text{ odd},\\
    J_n &\text{otherwise},
  \end{cases}
$$
where $J_n$ is the product of distinct witnesses at $n$. Indeed $p\mid C_D$ forces $v_p(C_n)=1$ by the [unramified lifting argument](return-rank.md#1-locate-the-old-factor), since the order is $D>2$. No other prime is shared. Thus a failure makes the ratio at most one, while a success makes it at least $D-1/p$, since a witness is at least $n-1$. This is a gap, not a way of deciding the side without arithmetic information.

For the Pell sequence $(P,Q)=(2,-1)$, take $D=6$ so $C_6=7$ and $B_6=V_{2p}+1$ with $V_j=\alpha^j+\beta^j$. At $p=5$ we obtain $7\cdot31^2$, giving ratio one and a genuine failure at 30. At $p=7$ we obtain $7^2\cdot4663$, giving ratio $4663/7$. Here the old 7 cancels out of the parity count, leaving the new prime 4663 at 42.

In both branches the elementary upper bound on $C_D$ now gives
$$
       \boxed{\log\operatorname{sf}(B_D)\le(1+o(1))\varphi(D)h}              \tag{7}
$$
along failures. In the first bullet the normalized left side even tends to zero. Also $\log B_D\le t\varphi(D)h+o(\varphi(D))$ by applying the maximum modulus bound directly at degree $\varphi(D)$, with error independent of $t$. Thus $\log\operatorname{rad}(B_D)\le(t+1+o(1))\varphi(D)h/2$.

For example, **it suffices** to prove $\log\operatorname{sf}(B_D)>(1+\epsilon)\varphi(D)h$ for some fixed $\epsilon>0$ and all sufficiently large $D,t$ in these two branches. The requested lower bound has no growing factor of $t$. The price is that $D$ can be exponentially large in $t$, and the assertion includes $D$ comparable to $t$. None of the lower estimates in §4 reach this size in general.

[The forest argument](escape-forest.md) extends (6) to arbitrary index factorizations with an explicit possible loss. [The sign argument](escape-complex.md) gives an independent obstruction for nonreal roots, even after allowing all patterns from lower conductors.

**Lean scope.** [EscapeMass](EscapeMass.lean) checks the radical loss for $U_n$, the totient scaling and a cutoff conditional on two estimates. [FilteredMass](FilteredMass.lean) checks the square-class shape and the product inequalities for any integer multiple of the absolute factor defined by the divisor recursion. The code uses the coefficient $C=-Q$. The identification with the homogeneous cyclotomic factor by factorization, the choice of $D$, asymptotics, and the lower-bound problem are paper steps. Run [the rebuild script](verify_filtered_mass.sh) from the repository root. See [compiler output](filtered-mass-lean.txt).

**Status.** [Finite tests](audit_escape_filter.py) check the identities and divisibilities, including genuine failures. The arithmetic bounds and asymptotics are proof drafts. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, audits and writing. No priority claim is intended.
