# Prime and composite conductors with many places above two

[Operator and graph theorem](many-norm.md) · [Earlier local calculation](recursive-norm.md) · [Composite valuation argument](composite-lift.md) · [Independent relative check](audit-relative-norm.py)

**Paper proof draft with computer-assisted examples.** Write $U_0=0,U_1=1,U_{n+2}=P U_{n+1}-Q U_n$ for coprime nonzero integers $P,Q$ with nonzero discriminant and nontorsion characteristic root ratio. A witness is an odd prime outside the discriminant dividing $U_n$ to odd order and dividing no earlier positive-index term.

The examples give a witness for every admissible pair at all indices
$$
  2^a3^b q^c,\qquad q\in\{353,641\},\quad a,b\ge0,\ c\ge1 .
$$
The inclusion of $b=0$ uses separate prime certificates. No bound on the exponents, coefficients or halving depth occurs. Some indices may overlap earlier results. The main result is a sufficient criterion with a variable number $r$ of dyadic places, including the composite case where the full-field digit test necessarily misses a quadratic class.

## 1. General criterion

Take $N=q$ or $3q$, $q>30$ prime, $q\equiv17\bmod24$. Write $F=\mathbb Q(\xi)^+$ for a primitive $q$th root $\xi$, $f=\operatorname{ord}_{\pm q}(2)$, $r=(q-1)/(2f)\ge2$. Require $f$ even. Thus $2^f=-1\bmod q$. Assume full circular digit rank in $F$ as in [the one-orbit proof](recursive-norm.md#2-from-a-failure-to-a-single-aligned-orbit). For $3q$ additionally assume

* 3 is primitive modulo $q$,
* the real units in $K=\mathbb Q(\zeta_{3q})^+$ have signature rank at least $q-2$. It suffices to use the sine quotients and $-1$.

For prime $N$ put $K=F$. Use one doubling orbit and the local norm operator $H$ from §2. There are two alternative sufficient tests.

1. **Direct version.** At each of the five centers exhibit a valid quartet with augmented rank $2r-1$ in [equations (1) and (2)](many-norm.md#1-the-operator-for-the-corrections). This works without a size bound beyond $q>30$.
2. **Uniform version.** Require $8\mid f$ for $N=q$, or $4\mid f$ for $N=3q$. Use the palette of §5 and either the [pattern ranks or scalar condition](many-norm.md). With $(k,l)=(2r,11)$ for $q$ and $(r,6)$ for $3q$, require
$$
                 q-l>(k^l-1)((l-1)\sqrt q+l)+5 k^l.
$$
For the scalar condition one can use $l=9,5$ respectively. There is no quartet search in this version.

**Conclusion.** All indices with odd prime support exactly that of $N$ have a witness. The order, rank and size conditions are sufficient. We have no proof of infinitude of qualifying $q$ or that the tests always succeed.

## 2. Class and norm inputs

Write $\sigma$ for doubling and $K_0=K^{\langle\sigma\rangle}$. The local degrees are $f$ for $F$ and $2f$ for the composite field. Indeed in the composite case represent a primitive root as $\tau\xi^i$, $\tau$ of order three, $i\ne0\bmod q$. Choosing the representative that fixes $\tau$ identifies the real Galois group with $\mathbb F_q^\times$ and doubling with $-2$. This generates the same subgroup as 2 since $f$ is even. The degree over $F$ is two and the involution belongs to this subgroup. In both cases $K_0=F^{\langle\sigma\rangle}$ has degree $r$ and 2 splits completely there.

Full digit rank in $F$ gives odd ordinary class number by the [circular unit index argument](recursive-norm.md). In the composite case the ordinary class number of $K$ is odd as well. To see this, $K/F$ ramifies at the unique prime over $q$ and at the unique prime over 3. At $q$ the ramification index in $K/\mathbb Q$ is $q-1$ and in $F/\mathbb Q$ is $(q-1)/2$. At 3 the quadratic inertia acts nontrivially and primitivity gives one place in $F$. No other places ramify. A sine unit $E_g$ of $F$ for a primitive root $g$ is a nonsquare residue at $q$ because it reduces to $g$. It cannot be a field norm from $K$ since a local norm unit at that ramified odd prime has square residue. The [ordinary ambiguous class number formula](orbit-ambiguity.md#1-the-ordinary-class-group-through-a-quadratic-tower) thus makes the fixed class group odd, since the factor $2^{2-1}$ is cancelled by the norm index. A nontrivial binary class group would have a nonzero fixed element under the involution.

Let $\mathcal S_0$ be the square classes in $K$ with even valuations everywhere finite and zero digit $L(u)=(\sigma u-u^2)/(2u^2)\bmod2$ at two, after removing even powers of two. These are unramified at all finite places. In the prime case this space is zero. In the composite case its signature is orthogonal to all unit signatures by quadratic reciprocity, since a local unit is a norm from an unramified extension. Unit signatures lie in the even-weight hyperplane by pairing with the totally negative class of the full cyclotomic extension over $K$, unramified at all finite places by [the composite argument](composite-lift.md). Hence the signature assumption makes the orthogonal space exactly the constants. A totally positive class in $\mathcal S_0$ is trivial by odd ordinary class number. **The only possible nontrivial class is negative at every real place.** This is a genuine relaxation at composite conductor.

For global classes of even finite valuations take a unit representative using odd ordinary class number. Norm it down to $K_0$. At its $r$ dyadic embeddings the two bits of this unit are exactly $d,n$ of the [operator argument](many-norm.md). The first bits of units of $K_0$ span $\mathbb F_2^r$. Indeed first bits of norms of units from $F$ are the componentwise absolute traces of their digits since $L$ is additive and commutes with the Galois action. On rational dyadic units it gives precisely the bit modulo four. The component traces are onto and the digits span. Dirichlet gives dimension $r$ of units modulo squares in $K_0$, so the first bits determine the second by one linear map $H$. It commutes with cyclic permutation and $H\mathbf1=0$ by the unit $-1$ downstairs.

### A lower-dimensional alternative to full circular digit rank

The proof also works with the following replacement for the full digit and signature hypotheses, retaining the order and congruence conditions. Require odd ordinary class number of $K$, only constant signatures on $\mathcal S_0$, and rank $r$ of the cyclic translates of $b(g)$ in §5. Here $g$ is a primitive root, taken equal to 3 in the composite case. The last condition concerns only the first bits of norms of sine units from $F$. It directly gives the spanning argument for $K_0$, which is all that is needed to define $H$. The ordinary class number makes the signature on $\mathcal S_0$ injective as above. Apply the composite sign arguments of §§3–4 in both cases. At prime conductor the alternating-sign argument uses all $j=1,\ldots,q-1$ with $j=i$ and the same quadratic character count, since $-1$ is a square. This reduction does not eliminate the need to control $\mathcal S_0$.

## 3. Starting on the orbit

By [powerOdd](PowerDescent.lean) it suffices to handle $N,2N$ for all pairs. The sampling stride strips repeated factors and is supported on the chosen base. A first index at two is at most three by the recurrence modulo two. Use the earlier squarefree arguments for $Q\equiv2\bmod4$ for [positive](trace-screen.md#a-uniform-check-in-the-real-root-case) and [negative](../sieve/squarefree-complete.md) discriminant. These are dependencies on paper proofs.

For the other rows use precisely the [five parameters](recursive-norm.md#2-from-a-failure-to-a-single-aligned-orbit) with roots $\eta_i=\xi^i+\xi^{-i}$ for $q$ or $\eta_i=\tau\xi^i+\tau^{-1}\xi^{-i}$ for $3q$. Thus $F_i=1-ta_i$ with $a_i=\eta_i$ at infinity and $a_i=1/(\eta_i-c)$ at $c=\pm1,\pm2$. Write $m=v_2(t)\ge2$, with $m\ge3$ at the even centers.

At failure every $F_i/F_j$ is in $\mathcal S_0$. Zero digit follows from congruence to 1 modulo four. Even valuations follow from the [prime](individual-collapse.md#2-arithmetic-input) or [composite](composite-lift.md#2-why-the-correction-disappears) calculation. In the composite case $q$ is totally ramified in $K$ and all denominator valuations there are common. At 3 the traces reduce from roots of order $q$ so neither an exceptional denominator nor a Lucas correction occurs.

In fact all ratios are square. For $3q$, if the generator ratio has negative signature, the signs of $F_i$ must alternate along a generator, hence be a fixed sign times the quadratic character of $i$ modulo $q$. Here is a short way to exclude that. Take $\tau=\zeta_3,\xi=\zeta_q$ and order representatives by exponents $j\equiv q\bmod3$ in $[1,3q]$, omitting the multiple of $q$. Since $j=q+3i\bmod 3q$, this follows the cyclic order of $i$ modulo $q$. The signs as a function of $2\cos(2\pi j/(3q))$ come from a linear function or a ratio of two linear functions. There are at most four sign changes around the circle. But consecutive $i,i+1$ both nonzero have opposite quadratic characters $(q-1)/2$ times, since $\sum_i\chi(i(i+1))=-1$ by substituting $1+1/i$. This exceeds four. Thus the generator ratio is totally positive, hence square, and its translates suffice.

At $m=2$ local squareness forces the absolute traces of all $\bar a_i$ to agree at each place by the Artin–Schreier equation. At infinity the total trace is one by the squarefree cyclotomic trace. At the odd centers in the prime case it is one by Gauss's lemma as in the earlier proof. For $3q$ put $w(z)=1/(1+z)$ in the full residue algebra. Then
$$
 \bar a_i=w(\tau\xi^i)+w(\xi^{3i}),\qquad
 \sum_{i\ne0}\bar a_i=w(\tau^q)+w(\tau)+(q-1)/2=1.
$$
Use the logarithmic derivative of $X^q-1$ and pair inverses in the second sum. Since $q\equiv1\bmod8$, both 2 and $-1$ are squares, forcing $r$ even. The differing component traces are permuted by conjugation, giving the contradiction at $m=2$.

For $m\ge3$ the [cyclic alignment proof](recursive-norm.md#deep-inputs) applies unchanged since $G$ is cyclic and the generator ratio is square. The orbit is indexed by $2^i$ up to sign in the prime case and $(-2)^i$ modulo $q$ in the composite case. On each such orbit all ratios have simultaneous square roots 1 modulo four at every dyadic place. The same holds within any translate. For the direct test we may also use two labels from each of two such orbits. In that case the product of the four $F_i$ has a global square root agreeing with the analytic product at every place, by multiplying two within-orbit roots of ratios times the two reference factors. We can start with the original global point minus the center at depth $m-1$, and apply (1) already on its first division. No agreement of individual roots between orbits is required.

## 4. Divisibility on usable quartets

In the composite case forbid quartets containing both $i$ and $-i$ modulo $q$. Thus vertices are partitioned into antipodal pairs. At 3 this ensures all differences are units. At $q$ each difference of two original traces has valuation one in $K$, since in factoring the difference only the factor with quotient $\xi^{i-j}$ vanishes and it is a uniformizer upstairs. At any finite center subtract twice the common denominator valuation. At other finite primes, including two, all differences are units by the root of unity factorization. For $q$ alone use the [prime calculation](two-place-norm.md#2-the-iteration-with-an-arbitrary-torsion-discrepancy). Consequently the cubic root differences all have the same even valuation locally. Scaling the abscissa by a square makes these differences units. As in the prime case, every global point has Kummer classes of even valuations. A coordinate at a zero is replaced by the product of the other two.

The local formal calculation is the [same split cubic calculation](terminal-trace.md#5-what-remains-at-arbitrary-depth). It uses distinct reductions, the aligned product and the rational leading residue 1. A point formal at every place has zero digit on each Kummer coordinate. In the prime case this gives divisibility immediately. In the composite case each coordinate has **constant** real sign by §2. We explain why this too is enough for a usable quartet.

At each embedding the coordinate for the least of the three real cubic roots is positive, also with the replacement rule. If the least root changes, at least two coordinates must be totally positive, so they and the third are squares. If the least root never changes, at least two of $R,T,S$ have constant sign. Every such scalar has $d=0$. Indeed pair it by quadratic reciprocity with units of $K_0$. At odd places even valuations suffice. At real places the constant sign gives no contribution since $[K:K_0]$ is even. At two the local symbols sum to the dot product of $d$ with the first bits of that unit by local norm compatibility and the odd-unit formula over $\mathbb Q_2$. These first bits span by §2. But two zero matching vectors make the rank in (1) at most $r-1$, contradicting usability. This proves the required global divisibility by the split Kummer criterion.

The formal doubling map between successive positive depths is bijective on these local disks as in [the recursive proof](recursive-norm.md#4-a-uniform-contradiction-including-the-last-correction). Thus the direct test suffices by the [arbitrary-depth induction](RecursiveNorm.lean).

## 5. Edge palettes and extension

On a single orbit the denominator bits are constant by Frobenius. They cancel in differences. Write $E_i$ for the sine quotients in $F$ and let $b(i)$ be their first bits in the $r$ places of $F$. For a primitive root $g$ modulo $q$ write $\rho$ for the resulting cyclic permutation. Then
$$
              b(g^j)=\sum_{k=0}^{j-1}\rho^k b(g)
$$
by the cocycle identity, with sign ambiguity killed by even $f$. The translates of $b(g)$ span by the unit digit test and trace surjectivity since the first bits of $-1$ vanish. They are therefore a basis. These sums depend only on $j\bmod 2r$, and every adjacent difference of successive sums is a basis vector.

**Prime.** The palette is $C=\{b(i)+b(j): i,j\ne0\bmod q\}$. The sine factorization gives $D_{ab}=b(a+b)+b(a-b)$ for trace labels $a,b$, since the fixed factor $2-\eta_1$ has digit 1 and trace zero. Require the new label $z$ to be a $(2r)$th power so it belongs to the doubling orbit. Independently prescribe the classes of $z\pm a$ for each old label.

**Composite.** Use $g=3$. For $u_i=\tau\xi^i+\tau^{-1}\xi^{-i}$ and $v_i=\xi^i+\xi^{-i}$ direct multiplication gives
$$
           N_{K/F}(u_i-u_j)=(v_{i-j}-2)(1+v_{i+j}).
$$
The first factor has zero first bits, and $1+v_k=\sigma_k E_3$. Thus the palette consists of the $r$ cyclic translates of $b(3)$, with colour determined solely by the $r$th-power class of $i+j$. Require the new label $z$ to be an $r$th power, exactly the chosen orbit. Prescribe the class of $z+i$ for each old vertex. These monic forms are distinct even if two old vertices are antipodes. To exclude $z=i$ as well as $z=-i$, remove at most five additional values.

For $l$ prescribed distinct forms, the multiplicative character expansion in [the earlier proof](two-place-norm.md#3-a-four-color-extension-property) gives at least
$$
       \frac{q-l-(k^l-1)((l-1)\sqrt q+l)}{k^l}
$$
choices. The extra margin in §1 covers the five exclusions in the composite case. The estimate applies also for fewer forms by monotonicity. The extension hypotheses of [the pattern theorem](many-norm.md) follow.

## 6. Why the traces cannot all vanish

In the prime case use [orbit parity](recursive-norm.md#3-a-trace-obstruction-inside-one-orbit). In the composite case let $x_i=x_0^{2^i}$ be the reduced roots at a fixed place, with period $2f$. The forbidden pairs are at distance $f$. If all valid disjoint tests vanish then
$$
             h(k)=\operatorname{Tr}_{2f}(x_0 x_k)
$$
is constant for odd $k$. Here the trace subscript is the residue degree. Indeed the positions $0,2,k,k+2$ are admissible at odd $k$ for $f\ge4$. Expansion gives $h(k-2)=h(k+2)$, and $h(-1)=h(1)$ by symmetry.

At infinity and the odd centers some place has absolute trace one by §3. The parity argument applies since $8\mid 2f$ and uses only odd lags. The even centers need a new argument because that trace can vanish.

Put $y_i=1/(1+\bar v_{(-2)^i})$ in the degree $f$ residue field. The relative trace from the larger field is
$$
                 x_i+x_{i+f}=y_i+y_i^2.
$$
Indeed the two original traces sum to $\bar v_{(-2)^i}$ and multiply to $(1+\bar v_{(-2)^i})^2$ in characteristic two. Take their reciprocals. By the prime odd-center trace calculation some place has $\operatorname{Tr}_f(y_0)=1$. Put $a(k)=\operatorname{Tr}_f(y_0y_k)$. For odd $k$,
$$
  0=h(k)+h(k+f)
    =\operatorname{Tr}_f((y_0+y_0^2)(y_k+y_k^2))
    =a(k-1)+a(k+1).
$$
Thus $a(0)=a(f/2)$ since $4\mid f$. Yet $a(0)=1$ and the antipodal product $y_0 y_{f/2}$ lies in the subfield of index two and has trace zero. This contradiction finishes the uniform proof. [PatternNorm.lean](PatternNorm.lean) verifies the reciprocal identity and even-lag induction.

## 7. Direct certificates and controls

The following positions are exponents of doubling, starting at position zero. They work in the direct test with no size inequality.

| $N$ | $r$ | Infinity | Odd centers | Even centers |
|---:|---:|---|---|---|
|353|4|0,1,2,4|0,1,2,6|0,1,2,4|
|1059|4|0,1,2,5|0,1,2,5|0,1,2,5|
|641|10|0,1,2,4|0,1,2,4|0,1,2,4|
|1923|10|0,1,2,15|0,1,3,16|0,1,2,15|

Use Python 3 with assertions enabled in this directory. All scripts use the standard library.

* [audit-many.py](audit-many.py) computes the norm of $E_g$ modulo eight by multiplying its conjugates. For $1+2a$ the two bits are $a\bmod2$ and $(a+a^2)/2\bmod2$. A dyadic factor is selected by splitting with the Frobenius orbit idempotents. Conjugation gives $H$ from the two bit vectors. [Output](audit-many.txt) gives $q,f,r,g$, first bits, second bits, first column of $H$, prime palette size, number of scalar tests and their left span. Zero $H$ at 1601 and 1889 is a genuine obstruction to this norm-only strategy. The palette calculation alone does not certify all arithmetic hypotheses.
* [audit-orbit-norm.py](audit-orbit-norm.py) verifies the arithmetic ranks, computes traces in a residue field, and tests the augmented rank via the left kernel. It also checks real minima directly for the composite examples. [Output](audit-orbit-norm.txt) gives $N$, orbit length, places, scalar span for the prime palette and the five sample quartets. A position at least the orbit length indicates a second orbit, with quotient the exponent of the primitive-root translate. The search uses a bounded initial list of positions and some mixed pairs at infinity. An empty entry records no certificate in this search, with no conclusion about the index.
* [audit-relative-norm.py](audit-relative-norm.py) separately checks both composite applications by cyclic polynomial arithmetic without residue-field factorization. It splits the fixed algebra by multiplying idempotents, uses relative norms for edges and relative traces for Gram entries, and fixes both constant masks before testing augmented column rank. For the finite centers put $e=c\bmod2$. The relative denominator is $v_i^2+1+e(v_i+1)$ and the numerator for the pair trace is $v_{i+j}+e(v_i+v_j)$ in characteristic two. The [results](audit-relative-norm.txt) give augmented ranks 7 and 19. The indexing of the places here reverses the first implementation, hence the reflected first column of $H$.
* [audit-pattern.py](audit-pattern.py) checks operator ranks for the general criterion as explained in the [graph proof](many-norm.md#3-using-the-tests). These are logically separate from the small direct certificates.

This leaves other odd supports, failures of the norm and unit tests, and the full formalization open. Even in the prime case there are fields where no choice of quartet can synchronize by (1), since $H=0$. Any universal argument must supply additional information in those cases.
