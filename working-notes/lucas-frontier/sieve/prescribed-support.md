# A sharper prime filter at a fixed prime-power conductor

**Proof draft for independent review.** The [odd-orbit argument](odd-orbit.md) already gives a density-one theorem in the coefficients, with an arbitrarily large prescribed finite support and prime density arbitrarily close to one. We address the loss at a **fixed** modulus. This matters because every additional prime can occur arbitrarily often and in any combination.

Fix a prime $r\equiv3\bmod4$. For all sufficiently large $a$ depending only on $r$, put $h=r^a$. The new filter on an index prime $p$ is
$$
 p\ne r,\qquad p\not\equiv\pm1\pmod h. \tag{1}
$$
Earlier the condition was $p^{r-1}\not\equiv1\bmod h$. The first deletion thus costs $2/\varphi(h)$ instead of $r^{1-a}$. This saves a factor of $(r-1)/2$ when $r>3$. The excluded unit classes are unavoidable for difference tests on the units modulo $h$ up to sign. The [finite criterion](faithful-lift.md) gives an explicit alternative, including $a=2$ in many cases.

**Claim.** Fix $h$ as above, an integer $B\ge1$ and a finite set $S$ of primes satisfying (1). For the moment assume $r>3$ and include 2 and 3 in $S$. Fix either Lucas coefficient to any nonzero integer. Among coprime choices of the other coefficient, a set of natural density one has the following property. There is a set of primes $\mathcal A$ containing $S$ of relative natural density
$$
 \left(1-\frac2{\varphi(h)}\right)\left(1-2^{-B}\right)
$$
such that every $n\ge3$ supported in $\mathcal A$ has a witness. Here $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$ with nonzero coprime $P,Q$ and distinct characteristic roots $\alpha,\beta$ of nontorsion ratio. A witness is a prime outside $P^2-4Q$ first dividing this sequence at positive index $n$ and occurring there to odd order.

The second deletion uses $B$ auxiliary primes at which the answer is forced to be zero. The claim also holds at $r=3$ with 3 omitted from $S$. Neither statement gives [Granville's eventual assertion](https://arxiv.org/abs/1212.6306) for each fixed sequence. A fixed positive loss of prime density here leaves an integer set of density zero.

![Different prime filters at conductor 49.](prescribed-support.svg)

## 1. The periodic test

Write $G=(\mathbb Z/h)^\times/\{\pm1\}$. This is cyclic of odd order $d=r^{a-1}(r-1)/2$. Identify it with the subgroup of squares by choosing the unique square representative of each opposite pair. Define
$$
 s(j)=[\text{the square representative in }[1,h-1]\text{ exceeds }h/2].
$$
For each $u\in G$ we will construct a test prime $\lambda_u\equiv1\bmod4h$ and a choice of $w$ of order $h$ modulo $\lambda_u$. For $z=w+w^{-1}$ require that $P,Q$ be units modulo $\lambda_u$ with $P^2/Q=z^2$. Taking $\delta=P/z$, the two reduced roots are $\delta w,\delta/w$ and
$$
 U_j/\delta^{j-1}=E_j(w)=(w^j-w^{-j})/(w-w^{-1}).
$$
For $r\nmid j$ this value is nonzero and its quadratic character bit depends only on $j\in G$ since $-1$ is square. Use bit zero for a square. We want
$$
 \eta_u(j)=s(uj)+s(u)+s(j)+s(1)\pmod2 \tag{2}
$$
as the bit of $E_j(w)$. We will make every $p\in S$ square modulo every $\lambda_u$.

For $n\ge3$ satisfying (1) on all its prime factors, let $C_n=\Phi_n(\alpha,\beta)$ be the homogeneous cyclotomic factor. By the Möbius product its quadratic character bit at $\lambda_u$ is
$$
 \sum_{b\mid\operatorname{rad}n}\eta_u(n/b). \tag{3}
$$
Indeed all relevant $U_j$ are units there and the total exponent of $\delta$ is $\varphi(n)$, even. Write $(T_g f)(j)=f(gj)$ on functions on $G$. Put
$$
 F=\prod_{p\mid n}(1+T_{p^{-1}})\,s
$$
over the binary field. Then (3) equals $F(un)+F(n)$ since the constants cancel. The only dependence on exponents is through the argument $n$.

Over $\overline{\mathbb F}_2$ the characters form a basis because $d$ is odd. Suppose a faithful character occurs in $s$ with nonzero coefficient. By (1) every operator in this product acts on that character by a nonzero scalar. Thus $F$ is nonconstant and some row gives bit one. [CharacterTransfer.lean](CharacterTransfer.lean) checks the nonvanishing of this individual component after any nonempty list of differences at an arbitrary sampling shift. It takes the character and its nonzero coefficient as inputs. From [the Lean project](../../lean/) run `lake build FirstPrimes.FibSampling` followed by `lake env lean ../lucas-frontier/sieve/CharacterTransfer.lean`. The character expansion and the arithmetic are on paper. We now establish the faithful-character assertion.

## 2. Detecting a faithful component by jumps

Take $a\ge2$. For each prime $v\mid(r-1)/2$ choose a root of unity $\tau_v\in\mathbb Z_r^\times$ of exact order $v$, by lifting a root modulo $r$. Use their reductions modulo $h$ in $G$. Let $W$ be the set of all products over subsets of these primes, including 1. Its elements are distinct of odd order, independent of $a$ as $r$-adic integers. Let $k=1+h/r$ have order $r$ in $G$. Consider
$$
 D=(1+T_k)\prod_{v\mid(r-1)/2,\ v\text{ prime}}(1+T_{\tau_v}).
$$
On characters this operator kills exactly the nonfaithful ones. Indeed a nontrivial kernel contains the unique subgroup of some prime order dividing $d$. Thus we need only show $Ds\ne0$.

Take $x$ uniform over the residues $1\bmod r$ modulo $h$, all of which are squares. Put $y_w=(wx\bmod h)/h$ on the circle $\mathbb R/\mathbb Z$ and let $\beta(y)$ indicate its upper half, using representatives in $[0,1)$. With $\bar w$ the least positive residue modulo $r$, we have
$$
 (Ds)(x)=\sum_{w\in W} f_w(y_w),\qquad
 f_w(y)=\beta(y)+\beta(y+\bar w/r)\pmod2.
$$
This uses $kwx=wx+\bar w h/r$ modulo $h$. Each $f_w$ has four distinct jumps since $r$ is odd, with consecutive gaps at least $1/(2r)$.

As $a$ tends to infinity, each $y_w$ is asymptotically uniform and **any two distinct coordinates** are asymptotically jointly uniform. Indeed for fixed integers $m,n$ the average of $\exp(2\pi i(my_w+ny_{w'}))$ vanishes by geometric summation unless $mw+nw'\equiv0\bmod r^{a-1}$. For distinct $w,w'$ the only exact relation over the integers is trivial, because the rational root of unity $w/w'$ in a nontrivial relation would have odd order and therefore be one. Each nonzero combination has finite $r$-adic valuation. The assertion follows by the Weyl criterion, including on intervals and rectangles by approximation.

Pairwise uniformity alone need not prevent a parity identity. We exploit the jumps by varying $x$ so that every change is rare. Choose $J>8r|W|$ and a fixed $b$ with $r^b>J^{|W|}$. Partition the $|W|$-dimensional unit cube into $J^{|W|}$ boxes of side $1/J$. Of the vectors
$$
 \left((w t\bmod r^b)/r^b\right)_{w\in W},\qquad 0\le t<r^b,
$$
two lie in the same box. Subtract their parameters to get $0<l<r^b$ such that all $wl/r^b$ modulo one have representatives $\delta_w$ of magnitude less than $1/J$. Here $w$ in each fraction denotes its reduction modulo $r^b$. No $\delta_w$ vanishes since $w$ is a unit.

For $a>b$ replace $x$ by $x+l r^{a-b}$. This preserves the prescribed residue modulo $r$ and translates each $y_w$ by $\delta_w$. The event that $f_w$ changes has limiting probability $\rho_w=4|\delta_w|$ by separation of the four jumps. Two such events have limiting intersection probability $\rho_w\rho_{w'}$. Write $Z$ for the number of changes and $R=\sum_w\rho_w$. Then $0<R<1$ and
$$
 \liminf_{a\to\infty}\Pr(Z=1)
 \ \ge\ \lim_{a\to\infty}\mathbb E[Z-Z(Z-1)]
 \ \ge\ R-R^2>0.
$$
Exactly one change reverses the parity. Hence for all sufficiently large $a$, $Ds$ is not identically zero. This proves the required assertion. At a particular small conductor one can test $Ds$ directly with no asymptotics.

## 3. Realizing the tests

Set $\zeta=\exp(2\pi i/h)$. The numbers $E_j(\zeta)$ for square representatives $j$ are real units. Indeed the numerator and denominator are roots of unity times conjugates of $1-\zeta$, which generate the same ideal over $r$. Let $L/\mathbb Q$ be a finite Galois extension containing $\zeta$, $i$, the square roots of these units and all $\sqrt p$ for $p\in S$. If $Q$ is fixed include $\sqrt Q$ as well.

Let $\kappa$ be complex conjugation and $\sigma$ any lift of $\zeta\mapsto\zeta^u$. Both $\kappa$ and $\sigma^{-1}\kappa\sigma$ act by inversion on $\zeta,i$ and agree on all rational square roots. On $\sqrt{E_j(\zeta)}$ the latter involution acts by the sign of $\sigma E_j(\zeta)$, which by the sine formula is $(-1)^{s(uj)+s(u)}$. Thus the product of the involutions fixes $\zeta,i$ and all indicated rational square roots, and gives exactly (2).

By Chebotarev, a positive-density set of rational primes admits a prime above it with this Frobenius. The theorem gives a conjugacy class, and changing the prime above realizes the chosen element. Exclude primes over $2h$, members of $S$ and divisors of the fixed coefficient. Reducing $\zeta$ gives $w$ of order $h$ in the prime field. The required character bits follow by Euler's criterion. The condition $P^2/Q=z^2$ can always be imposed on the varying coefficient. If $Q$ is fixed it is square by the extra field inclusion.

For $B$ additional tests use identity Frobenius in the same field. At each such prime, impose the analogous coefficient condition. All the bits in (3) now vanish, since all the square roots are fixed. These extra tests can be chosen even when neither coefficient is allowed to vanish locally.

## 4. Returning primes and density

Choose distinct test primes throughout. Take all primes satisfying (1), excluding the test primes and requiring primes outside $S$ to be nonsquares at one or more of the $B$ additional tests. This gives $\mathcal A$. The density in the claim follows from the Chinese remainder theorem and the prime number theorem for arithmetic progressions. The two excluded classes cost $2/\varphi(h)$ and each additional test halves the remaining proportion of primes square at all those tests. The finite exceptions do not affect density.

Suppose $n\ge3$ is supported in $\mathcal A$. By [the order calculation](odd-orbit.md#1-the-only-possible-extra-odd-factor), every prime of odd valuation in $C_n$ not dividing $n$ is a witness. For $q\mid n$ dividing $C_n$, the reduced ratio has order $n/q^{v_q(n)}$ dividing $q-1$ or $q+1$. Thus if $p>q$ also divides $n$, then $p=q+1$, requiring $q=2,p=3$. Both are in $S$ when allowed.

Consequently if a witness is missing, up to sign and squares $C_n$ is a product of members of $S$ and at most one prime outside $S$. The latter would give bit one at some additional test, impossible since the sign and members of $S$ are squares there. This leaves only squares at every test, contradicting §1.

For each required test choose a disjoint list of eligible primes with divergent reciprocal sum. This is possible by positive prime density and partial summation, splitting each of the finitely many Frobenius classes into as many lists as necessary. For a finite subset of any list the relative density among coprime coefficient choices missing all the prescribed residues is $\prod_\lambda(1-1/\lambda)$ by the Chinese remainder theorem. This tends to zero. Thus almost every eligible coefficient choice hits every list, as in [the earlier density argument](odd-orbit.md#5-how-often-the-required-tests-exist). This uses the ordinary Chebotarev density theorem, for example [Serre, 1981](https://www.numdam.org/item/PMIHES_1981__54__123_0/).

Alternatively fix all probes in advance to get one common set $\mathcal A$. Taking $P=t$ an odd prime away from the probes and $Q\equiv1\bmod t$ gives a witness at index two as well. Prescribe $Q\equiv t^2/z^2$ at each probe. Arbitrarily large positive or negative $Q$ give coprime pairs with both discriminant signs. For $|Q|>t^2$ nontorsion follows since $P^2/Q$ is not an integer. Here $r$ can first be chosen away from any prescribed finite set and $a,B$ large enough to include that set and give prime density arbitrarily close to one.

## 5. Small checks and limits

At $h=49$ the earlier filter removes six of the 42 unit classes. The new one removes only two. The [script](audit_prescribed_support.py) checks the mixed difference directly. It also gives explicit rows at 9 and 11. At 9 take $(\lambda,z)=(17,7),(37,5)$, giving bits $11,10$ on classes 2 and 4 respectively. At 11 the four choices $(89,7),(109,19),(197,79),(241,28)$ give the independent rows $1111,1100,1010,1011$ on classes 2 through 5. Here $w$ may be in the quadratic extension and $z=w+w^{-1}$ is still in the prime field. These row bases detect a nonsquare for every product of primes satisfying (1), since on a cyclic group of prime order every nonidentity translation difference is invertible on functions of sum zero. These explicit rows alone need separate control of returning primes.

The improvement is pointwise at a fixed conductor. A prime congruent to one at every conductor in any finite collection still kills all the corresponding difference operators. The density-one argument does not allow a countable intersection over supports. This is a paper proof with no end-to-end Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
