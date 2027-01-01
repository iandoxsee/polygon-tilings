# A two-constant reduction for simple primitive divisors

This is an alternative on paper. The [Lean proof of finiteness](granville-proof.md#the-second-use-bounds-all-failing-coefficients) uses a different split, a larger relative degree bound and a coarser coefficient estimate.

We use the notation and the local height calculations of [the varying-field draft](varying-field-abc.md). This note gives a conditional finite box even for **multiplicity one**. It uses two specializations of the external height inequality. The constants are existential. No numerical bound for either constant is asserted.

For an admissible pair $(P,Q)$ put $g=\alpha/\beta$ and $h=\log\max(|\alpha|,|\beta|)\ge\frac12\log 2>1/3$. Write $S_n$ for the product of the simple primitive primes off the discriminant. We use the [source declaration](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean) and the [cost and charge definitions](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/FieldTerms.lean). For $(x,1-x,-1)$ in a field $E$ over $F$ with $[E:F]\le b$ this gives

$$
 h(x)\le (1+\varepsilon)(R_E(x)+\mathrm{charge}(F,E))
       + C [F:\mathbb Q]^u (1+\delta_F).
$$

The arity is 2 throughout, so the exceptional polynomial is 1. Integer upper bounds on the constants suffice.

* Take $C\ge0$ for $(\varepsilon,b,u)=(1/8,1,1/8)$. Set $B=360(C+1)$ and $N=4B^6$.
* Take $D\ge0$ for $(\varepsilon,b,u)=(1/(18B^3),2,1)$.

**Claim.** If $n>30$ and $S_n=1$, then

$$
 n\le N,\qquad h\le D/2+10,\qquad
 |P|\le 2e^{D/2+10},\qquad |Q|\le e^{D+20}.
$$

The last two bounds follow by taking the sum and product of the roots. This implies finiteness of the exceptional triples without an appeal to Faltings. It does not show that the box is empty.

## 1. An elementary index split

Fix any positive integer $t$. Put all distinct prime factors of $n$ below $t$ in $m$. List the remaining $r$ distinct prime factors in increasing order. Leave the largest $j=\lceil r/(t+1)\rceil$ out of $m$, putting the first $r-j$ into $m$ once each. Let $k=n/m$. The omitted list $L$ consists exactly of the primes dividing $k$ but not $m$.

Each $p\in L$ is at least $t+r-j\ge tj$. The first $r-j\le tj$ primes of the sorted list have product at most $(\prod_{p\in L}p)^t$. These statements include $r=0$ with the empty product convention. Thus

$$
 m\le t^t k^t,\qquad n\le t^t k^{t+1},\qquad 2^{|L|}\le k,\qquad
 t\sum_{p\in L}k/p\le k.
$$

This also gives the full asymptotic in the draft without prime distribution estimates. For fixed $t\ge2$ take $u=1/(2t)$, hence $[F:\mathbb Q]^u\ll_t\sqrt k$ for $F=K(\mu_m)$ and $K=\mathbb Q(\alpha,\beta)$. The field cost divided by $kh$ tends to zero uniformly, since $\log n=O_t(1+\log k)$ and $k\to\infty$. The other errors apart from old orders tend to zero after the same normalization. Equation (4) of the draft gives a lower limit for $\log S_n/(\varphi(n)h)$ of at least $(1-\varepsilon)/(1+\varepsilon)-1/t$ when positive. The upper limit is at most $1/(1-1/t)$ because $\varphi(n)/(k\varphi(m))=\prod_{p\in L}(1-1/p)\ge 1-1/t$. First send $n$ to infinity with both parameters fixed, then take $t$ arbitrarily large and $\varepsilon$ arbitrarily small.

## 2. A threshold in terms of the first constant

Take $t=2$, $F=E=K(\mu_m)$, $x=g^k/\zeta$, with any primitive $m$th root $\zeta$. Put $z=k^{1/4}\ge1$. Since $\log k\le 2z$ (maximize $\log k/k^{1/4}$), the draft's bounds give

$$
 f^{1/8}\le (8k^2)^{1/8}\le 2z,\quad
 (1+\delta_F)/h\le 1+3(1+\log 8+2\log k)\le25z,
$$
$$
 B_n/h\le 4+3\log(32k^3)\le34z,\qquad
 (1+|L|)\log2/h\le 2(1+4z)\le10z.
$$

Substitute these into (4). The old-order contribution has reciprocal sum at most $1/2$. The remaining simple contacts of exact order $n$ have weight satisfying

$$
 T_\zeta/h\ge (7/9-1/2)k-100Cz^2-78z
     \ge (5/18)k-100(C+1)\sqrt{k}.
$$

If $n>4B^6$ then $k>B^2$ and the right side is positive. The local argument in the draft yields $S_n>1$. For integer-scaled estimates one can replace $\sqrt k$ by any integer $E_0\le2\sqrt k$ that majorizes it, including the ceiling, and use $720$ in place of $360$.

## 3. A height bound for all remaining indices

Now fix $31\le n\le N$. Use $F=\mathbb Q$, $E=K$, $x=g^n$, and the second specialization. This changes the base field so its cost is exactly 1. The relative degree is at most two. The source divides the charge by $[E:\mathbb Q]$. For a quadratic field each ramified rational prime $\ell$ has one place with $e=2$ and residue degree one, contributing $(\log\ell)/2$. All unramified places contribute zero. This remains true at 2. Since the field discriminant divides the order discriminant $\Delta$,

$$
 \mathrm{charge}(\mathbb Q,K)
 \le \tfrac12\log|\Delta| \le h+\log2.
$$

For $K=\mathbb Q$ the charge vanishes.

Retain **all** finite places outside $Q$ for now. At such places both roots are units. Let $R$ denote the contact weight there, $M$ the corresponding weight with multiplicities, and $T$ the simple contact weight. The omitted radical is at most $\log|Q|\le2h$. The tuple contains a unit coordinate, so these contacts are exactly the places contributing to the radical outside $Q$. Hence

$$
 R\ge(nh-D)/(1+\varepsilon)-3h-\log2,\quad
 M\le nh+\log2,\quad T\ge 2R-M.
$$

An exact order $n$ contact cannot lie above $\Delta$ (there $g$ reduces to 1), above a divisor of $n$ (the residue multiplicative group has order prime to its characteristic), or over 2 (the residue field has size at most 4). Consequently the exact order contacts are unramified and descend by the same Binet argument as in the draft. Discriminant contacts have been included among old orders, avoiding a second charge for them.

Write $\phi=\varphi(n)$ and $A(X)=(X^n-1)/\Phi_n(X)$. Every proper order contact contributes to the algebraic integer $\beta^{n-\phi}A(\alpha/\beta)$, since its reduced order $d<n$ divides $n$ and $X^d-1$ divides $A(X)$ over the integers. This integer in $K$ is nonzero by nontorsion. Bounding its normalized log norm at every embedding, the total old contact weight is at most

$$
 (n-\phi)h + \log\max_{|w|\le 1}|A(w)|.
$$

Indeed, if the image of $\alpha$ is larger, reverse the polynomial. Its reversal has the same supremum over the closed unit disk by the maximum modulus principle. Thus

$$
 \log S_n \ge (\phi-6-2\varepsilon n/(1+\varepsilon))h
                   -2D-3\log2-\log\max_{|w|\le1}|A(w)|.
$$

## 4. Controlling the old polynomial

A first bound $|A(w)|\le 2^{n-\phi}$ from the roots already gives finiteness. The following refinement removes this linear loss from the height cap.

Let $\omega=\omega(n)$ count distinct prime factors. On the circle $|w|=\rho=n/(n+1)$, the identity

$$
 A(w)=\prod_{d\mid n,\ d<n}(w^d-1)^{-\mu(n/d)}
$$

has $2^{\omega-1}$ numerator factors and $2^{\omega-1}-1$ denominator factors. Each numerator is bounded by 2 and each denominator has modulus at least $1-\rho$. Thus the supremum there is at most $(4n)^{2^{\omega-1}}$. Applying the maximum modulus principle to the reversed polynomial on the disk of radius $1/\rho$ bounds the supremum on the unit circle by $\rho^{-(n-\phi)}$ times the supremum on the smaller circle. This factor is at most $e$.

For every prime power $p^a\parallel n$,

$$
 \frac{\varphi(p^a)}{2\sqrt{p^a}}\ge\frac{p-1}{2\sqrt p}.
$$

The right side is at least 1 for $p\ge7$ and the product of the three smaller factors for $2,3,5$ equals $1/\sqrt{30}$. It follows that $\phi\ge 2^\omega\sqrt{n/30}$. Since $\log(4n)\le\sqrt n$ for $n\ge31$ by differentiation,

$$
 \log\max_{|w|\le1}|A(w)|\le 1+(\sqrt{30}/2)\phi.
$$

For $n>30$ the convenient stronger estimate $16n\le9\phi^2$ holds. When $\omega\ge3$, the Euler bound above gives $64n\le30\phi^2$. When $\omega\le2$, the two smallest possible primes 2 and 3 give $\phi\ge n/3$, and $n^2\ge16n$. Thus $\phi\le11$ would force $n\le68$. Direct computation of the totient on $31\le n\le68$ gives $\phi\ge12$, as verified in HeightCap.lean.

Now $n\le4B^6$ implies $(2n)^2\le16n B^6\le9\phi^2 B^6$, so $\varepsilon=1/(18B^3)$ gives $2\varepsilon n\le\phi/6$. In particular $\phi-6-2\varepsilon n/(1+\varepsilon)\ge\phi/3$. Under failure we conclude

$$
 h\le \frac{6D}{\phi}+\frac{3(1+3\log2)}{\phi}+\frac{3\sqrt{30}}2
       \le D/2+10.
$$

## Verification boundary

The Lean Std file IndexSplit.lean imports LayerPrimitive.lean. It constructs the split for all positive integers, proves the reciprocal and size bounds, and checks the threshold arithmetic for both exact and rounded obstructions. HeightCap.lean checks the totient cutoff from the two Euler estimates, the loss calculation and the final scaled bound. Its finite totient check uses the Lean kernel. The real inequalities, number-field arguments and external theorem are separate mathematical inputs. In particular, the source theorem quantifies existentially over $C$ and $D$. The displayed reduction alone supplies neither a computable search box nor a verification of the cutoff 30.
