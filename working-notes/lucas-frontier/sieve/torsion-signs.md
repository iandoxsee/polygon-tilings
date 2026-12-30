# Keeping both signs through arbitrarily many halvings

**Computer-assisted proof draft.** We want a witness regardless of how large a power of two divides a coefficient difference. A proposed shortcut through a quadratic extension fails systematically when two splits. We replace it by one binary matrix on the local choices of two-torsion. The same matrix works at every depth.

![The rank test at 331 has 22 columns and only two constant choices of independent bits.](torsion-signs.svg)

## 1. Scope

Take coprime nonzero integers $P,Q$ with $P$ even, distinct roots of $X^2-PX+Q$ and nontorsion root ratio. Both real and complex roots are allowed. Write $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime outside $P^2-4Q$ first dividing at the given index and occurring to odd order.

For a prime $p\ge17$ the criterion below gives witnesses at **all $p^b,2p^b$**, $b\ge1$. There is no bound on the dyadic depth. The checks give the following precise list of successes in the indicated sample.

* Among the 45 primes $17\le p\le499$ with $p\equiv3,5\bmod8$, the criterion passes for all except $29,163,197,277,349,373,397,421,491$. In those nine cases the first test stops. No counterexample is asserted.
* It also passes at $643,691,1579$. These are individual examples.

The new ingredient relative to [the earlier descent](half.md#synchronizing-the-local-choices) is that [alignment by Frobenius](edge-cycle.md#align-the-roots-at-every-dyadic-place) and the explicit first half remove all the columns for the choice of center sign. Only the torsion columns remain. A trace gives the last contradiction. No priority or new universal index claim is made.

## 2. The one-coordinate shortcut fails

Let $K=\mathbb Q(\zeta_p)^+$, $d=[K:\mathbb Q]$, $\sigma$ the doubling automorphism, $h$ the number of places over two, and $\mathcal B=\mathcal O_K/2$. Write
$$
 L(x)=(\sigma(x)-x^2)/(2x^2)\bmod2
$$
on dyadic units, removing even powers of two componentwise when valuations are even. Each place is fixed by $\sigma$. The digit is additive on products, kills squares, and vanishes exactly on classes giving split or unramified quadratic algebras locally. Indeed $\sigma(x)$ must be square modulo four, which is equivalent to the same property for $x$. Use the separable reduction of the quadratic after subtracting a square and dividing by four.

Consider the [attempted iteration](depth-four.md#conditional-iteration-to-arbitrary-depth) when the narrow class number of $K$ is odd and $h>1$. Its element $-r=D_*\sigma^n D_*$ has nonzero digit at each dyadic place. The extra hypothesis on $K(\sqrt{-r})$ **cannot hold**.

Indeed the map on units modulo squares to $\mathcal B$ is injective by odd narrow class number, and bijective since both dimensions are $d$ by Dirichlet. Take any nonempty proper subset of the dyadic places. Choose a unit $v$ whose digit equals that of $D_*$ there and zero elsewhere. Then $v\sigma^n v$ has the local class of $-r$ on the subset and of one elsewhere. For on the subset $v/D_*$ gives an unramified or trivial class, hence one fixed by $\sigma^n$. Off the subset use $v$ itself. The resulting unit is neither square nor $-r$ times a square globally. Its square root therefore gives a nontrivial quadratic extension of $K(\sqrt{-r})$, split above two and unramified at all other finite places. This explains why tracking a second coordinate matters.

## 3. The two tests

Use the full notation of [the depth-four calculation](depth-four.md). Choose $3\le j<\operatorname{ord}_{(\mathbb Z/p)^\times/\{\pm1\}}(2)$ with $g_j\ne g_{j-2}$ at the even centers. Here $g_i$ counts modulo two the odd $1\le x\le d$ whose folded residue $|2^i x|_p$ is odd. Such a $j$ exists for every $p\equiv3,5\bmod8$ by [the overlap argument](depth-three.md#3-even-centers). Write $\eta_i=\zeta_p^i+\zeta_p^{-i}$ and set
$$
 (a,b',k,f)=(\eta_1,\eta_2,\eta_{2^{j-1}},\eta_{2^j}),\quad
 r=(a-b')(f-k),\qquad t=(a-k)(f-b').
$$

**Unit test.** Require the digits of $-1$ and of the real circular units $E_v=\zeta_p^{(1-v)/2}(1-\zeta_p^v)/(1-\zeta_p)$ for odd $3\le v<p$ to have rank $d$. Then the ordinary class number is odd by the [circular unit index argument](half.md#the-field-and-the-initial-test). Every element with even valuations everywhere is a unit times a square, since its ideal is a square and there is no two-torsion in the class group. Its digit determines the unit class, hence the vector of its real negative signs. Call this linear map from digits to signs $S$.

**Sign test.** Let $\alpha,\beta$ each have one bit per dyadic place, viewed as elements of $\mathcal B$ fixed by squaring. Form
$$
 x=\alpha L(rt)+\beta L(r),\qquad
 y=\alpha L(-r)+\beta L(r(r-t)).
$$
At each real embedding output the corresponding bit of $S(x),S(y),S(x)+S(y)$ according as the least of $0,r,t$ there is $0,r,t$. Require the map on these $2h$ input bits to have rank $2h-2$.

Its two constant directions always lie in the kernel. For the curve $Y^2=X(X-r)(X-t)$ the two Kummer classes of $X,X-r$ at $(0,0)$ are $rt,-r$, and at $(r,0)$ they are $r,r(r-t)$. At a zero of a coordinate one uses the product of the two differences from the other roots. The coordinate of the least root is always positive, including at that root under the replacement convention. The third class is the product of the first two. Thus the rank condition says exactly that the only possible patterns are constant.

## 4. Iteration

At $p,2p$ take $z=\pm(P^2/Q-2)$ respectively and choose $z_0=2$ or $-2$ congruent to $z$ modulo eight. Nontorsion gives $z\ne z_0$. Write $m=v_2(z-z_0)\ge3$. At failure the ratios of $T_i=(z-\eta_i)/(z_0-\eta_i)$ are squares by the [even valuations and digit argument](depth-three.md#2-from-a-missing-witness-to-a-periodic-overlap) and the unit test. At depth three the four-edge argument already contradicts the choice of $j$.

At $m\ge4$ the [first explicit half](depth-four.md#first-half-with-matching-signs) gives a global point formal at all dyadic places, of depth $m-2$ with the stated leading residue $D/y_0$ there. Here $D$ is the derivative of the cubic coordinate at the center and $y_0$ the ordinate there. The same formulas apply at every $m\ge4$ as the slope and the three square roots have valuation $1-m$ and their pairwise sums have valuation $2-m$.

Suppose the current such point has depth $e\ge2$. Its three Kummer coordinates have even valuations everywhere. Away from $p$ the roots are integral with unit differences, so negative valuations are even by the cubic equation and at most one coordinate has positive valuation. At $p$ first scale the three roots by the inverse square of a uniformizer, since all their differences have valuation two. At every dyadic place the coordinates are local squares because for the formal parameter $w=-X/Y$ one has
$$
 w^2(X-e_i)=1+(r+t-e_i)w^2+O(w^4),\qquad e_i\in\{0,r,t\}.
$$
Thus all three are squares globally by the unit test. There is a global half $H$ by the [explicit formula](half.md#the-one-digit-calculation).

At each dyadic place $v$ there is a formal half $H_v$ of depth $e-1$ with the same leading residue, by the [doubling series](depth-four.md#second-half-with-arbitrary-local-torsion). Its three coordinates have zero digit even at depth one, by the same expansion modulo four. Express
$$
                 H-H_v=\alpha_v(0,0)+\beta_v(r,0)
$$
in the two-torsion group. The Kummer homomorphism now gives precisely $x,y$ of §3 as the digits of the first two coordinates of $H$. These coordinates have even valuations by the same root argument. The signs of the least coordinate force the output of the sign test to be zero. Thus $\alpha,\beta$ are constant. Subtract that single global torsion point from $H$ to obtain a global formal half with the desired leading residue at every place.

Repeat down to depth one. At depth one the local norm character of $X-r$ has product $(-1)^{g_j+g_{j-2}}=-1$ by the [trace calculation](depth-four.md#second-half-with-arbitrary-local-torsion). Yet even valuations force a signed-square rational norm, a contradiction. Sampling at odd stride $p^{b-1}$ keeps the companion term even and $Q$ odd, proving the exponent statement.

## 5. Reproduction

With Python 3 and SymPy run `python3 audit_torsion_signs.py` and `python3 verify_torsion_signs.py`. The first [calculation](audit_torsion_signs.py) uses trace coordinates with $\eta_i\eta_j=\eta_{i+j}+\eta_{i-j}$. In these coordinates
$$
 L(E_v)=\sum_{i=1}^d \left(\lfloor vi/p\rfloor\bmod2\right)\eta_{vi},\qquad
 L(\eta_a-\eta_b)=1+L(E_{a+b})+L(E_{a-b})
$$
with odd lifts of the subscripts. The first formula follows by expanding the two geometric sums as in [the sign calculation](odd-spectrum.md#3-calculating-the-same-signs-in-the-digit), and the second by factoring the trace difference and using $L(\eta_1-2)=1$. Sums over doubling orbits form a basis of the component bits.

The [second calculation](verify_torsion_signs.py) recomputes the successes in the cyclotomic polynomial ring by direct squaring, uses conjugates of a single primitive-root unit, verifies all three difference signs and removes a common torsion choice before elimination. It takes the suggested $j$ from the first calculation and verifies the overlap inequality separately. At 331 the 11 places give 22 columns of rank 20, with $j=3$. Both implementations find full rank on the normalized columns at every successful unit test in the stated sample.

[AlignedDepth.lean](AlignedDepth.lean) checks the constant-pattern deduction and iteration with arithmetic, lifting and injectivity as explicit hypotheses. From the Lean project run `lake env lean -DwarningAsError=true ../lucas-frontier/sieve/AlignedDepth.lean`. The field arguments and the concrete rank certificates remain outside Lean. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, pressure testing and writing.
