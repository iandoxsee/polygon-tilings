# Local tests when circular signatures are deficient

[Individual collapse](individual-collapse.md) · [Local dimension](local-dimension.md) · [Index argument](../sieve/orbits.md#1-a-relative-square-test) · [Lean implications](ProjectedCollapse.lean) · [Audit](audit-projected.py) · [Independent check](audit-projected-direct.cpp)

**Proof draft for review.** Missing signatures need not disable the test. Norms to smaller fields still have square class constraints. There is an unconditional projection for every prime, useful in particular at $p\equiv1\bmod8$. Separating the other projections by exact odd order gives a stronger test. It can remain effective even if there is no nontrivial odd subgroup on which all the missing characters vanish.

Use admissible coprime $P,Q$, $Q\not\equiv2\bmod4$, a prime $p\ge17$, $n=p,2p$ and $s=1,-1$ respectively. Write
$$
 d=(p-1)/2=bw,\quad b=2^{v_2(d)},\quad w\text{ odd},\quad
 K=\mathbb Q(\zeta_p)^+,\quad \eta_i=\zeta_p^i+\zeta_p^{-i}.
$$
The index set is $G=(\mathbb Z/p)^\times/\{\pm1\}$ of order $d$. Fix an odd primitive root $g\bmod p$ and let $\sigma$ be its action on $K$.

## 1. A test requiring no signature computation

Let $H\le G$ be the subgroup of odd order $w$. At **any failure**, for every pair of cosets $I,J$ of $H$,
$$
 \left(\prod_{i\in I} B_i\lambda_i\right)
 \left(\prod_{j\in J} B_j\lambda_j\right)
 \quad\text{is square in }K,                                      \tag{1}
$$
where $B_i=P^2-Q(2+s\eta_i)$, $\lambda_i=1$ if $PQ$ is even and $\lambda_i=1+c\eta_i$ otherwise with $c=\pm1$ congruent to $sQ\bmod4$.

Indeed keep the [normalization](individual-collapse.md#2-arithmetic-input)
$$
 U_i=B_i/(\delta\lambda_i(-\pi_i)^e),\qquad \pi_i=2-\eta_i.
$$
Here $e$ is the common parity above $p$, and $\delta=1$ for $4\mid Q$, $\delta\equiv-sQ\bmod4$ for even $P$ and $\delta=-1$ otherwise. At failure each $U_i$ has even valuations and is a unit square modulo four at two. These properties descend by norm to $F=K^H$. In particular the quadratic extension defined by each norm is unramified at all finite places of $F$.

The circular unit $E_g=\zeta_p^{(1-g)/2}(1-\zeta_p^g)/(1-\zeta_p)$ has norm $-1$ to $\mathbb Q$ by Gauss's lemma. Thus the sign vector of its norm to $F$ has odd weight. Its translates span all signatures, since the cyclic shift ring over the binary field of length $b$ is $\mathbb F_2[X]/(X+1)^b$ and evaluation at one is nonzero. By the prime-conductor index formula for subfields, recalled in §2, the ordinary class number of $F$ is odd. The narrow class number is therefore odd as well. The norms of $U_i$ are squares by class field theory. Since $\pi_i/\pi_j$ is square by the sine quotient, the common correction cancels in (1).

For $b=1$ there is only one coset, and for $b=2$ the two distinct cosets together give the full product. For $b\ge4$ we can prove a gain even when the entire product passes the local square test.

**Quantitative gain.** Suppose $p\equiv1\bmod8$ and $\ell\equiv\pm1\bmod p$ is prime, $\ell\ge64d^2$. At a place over $\ell$ write $t_i$ for the reduced traces. They are distinct in $\mathbb F_\ell$. Fix any two distinct cosets $I,J$ and a choice of the coefficient row. There are at least $\ell/8$ values $x\in\mathbb F_\ell$ for which the complete product of the adjusted factors is a nonzero square but (1) fails locally. In particular the test rejects individual candidate residues for arbitrarily large $p$ in this progression with no rank hypothesis.

To see this, put
$$
 f=\prod_{i\in I\cup J}(x-t_i)\lambda_i,\qquad
 q=\prod_{i\notin I\cup J}(x-t_i)\lambda_i
$$
using reduced units. Take $x=s(P^2/Q-2)$, obtainable for any $x\ne-2s$ by $P\equiv1$ and $Q\equiv1/(2+sx)$ modulo $\ell$. The prescribed mod-four row can be imposed independently. Both products have even degree, so the scalar $sQ$ disappears from their characters. The polynomials $f,q,fq$ are nonconstant with simple roots. Sum $(1-\chi(f))(1-\chi(q))/4$ off the $d$ roots and $\pm2$. By the quadratic Weil bound this counts at least
$$
 (\ell-4(d+2)-3d\sqrt\ell)/4\ \ge\ \ell/8
$$
points with both products nonsquare, proving the assertion. This measures the gain over testing just the complete adjusted product at that same prime. No claim is made that every prime this large forces the divisibility condition of §3.

## 2. Keeping every good odd order

A stronger general rule uses all subfields of odd relative degree together. Define
$$
 S(X)=\sum_{j=0}^{d-1}[\lfloor g r_j/p\rfloor\text{ odd}] X^j,\qquad
 r_j=\min(g^j\bmod p,-g^j\bmod p),
$$
with least nonnegative residues. For each $m\mid w$ mark $m$ bad if $\gcd(S,\Phi_m)\ne1$ over $\mathbb F_2$, where $\Phi_m$ denotes the cyclotomic polynomial. Let
$$
 A(X)=\prod_{m\text{ bad}}\Phi_m(X)^b .
$$
Here $1$ is never bad. No multiplicity is discarded in the factors retained in $A$. In the vector space $K^\times/K^{\times2}$, written additively, the rule at failure is
$$
                     A(\sigma)[U_1]=0.                             \tag{2}
$$
In particular the cyclic span has dimension at most $\deg A$, even if the narrow class group has not been computed.

**Proof.** Write $E$ for the unit group of $K$ and $C$ for the circular units generated by $-1$ and the sine quotients. On finite 2-primary modules decompose for the subgroup of odd order $w$ by exact character order $m$. This is an integral decomposition at two. Concretely the projector to orders dividing $m$ averages over the subgroup of order $w/m$. Subtract the projectors of all proper divisors recursively. Orthogonality follows by multiplying averages, or by the coprime factorization of $X^w-1$ over the 2-adic integers. On binary modules the exact $m$-part for $\sigma$ is killed by $\Phi_m(\sigma)^b$ since $\sigma^b$ generates the odd subgroup. Inversion preserves these parts.

For each $m\mid w$ let $F_m$ be the degree $bm$ subfield. At two, the orders of the following invariant groups agree:
$$
 |(E/C)_{(2)}^{\operatorname{Gal}(K/F_m)}|
       = |\operatorname{Cl}(K)_{(2)}^{\operatorname{Gal}(K/F_m)}| .
$$
Indeed extension and norm identify the right hand side with the 2-part of $h(F_m)$ since the relative degree is odd. For units, invariants are exact after localizing at two, and the invariant circular subgroup equals the norm subgroup there by odd averaging. The index of the group generated by $-1$ and the normed sine quotients in $E_{F_m}$ equals $h(F_m)$. This is the prime-conductor subfield regulator formula proved in [Two odd orbits §1](../sieve/orbits.md#1-a-relative-square-test). It uses the product over the nontrivial characters of $F_m$, all of conductor $p$. The inherited sign $-1$ is already a norm here. Taking binary logarithms of the invariant orders and separating divisor sums now gives equality of the orders on each exact $m$-part. [exactOrders](ProjectedCollapse.lean) checks this last step.

For good $m$, the translates of $S$ span the entire signature component of dimension $b\varphi(m)$, by the Chinese remainder theorem modulo $X^d+1$. These translates are signatures of circular units. The corresponding component of $E/E^2$ has exactly that dimension. Indeed the sum over orders dividing $m$ is the dimension of $E_{F_m}/E_{F_m}^2$, namely $bm$, by odd averaging and Dirichlet. Thus the $m$-component of $E/C$ has no 2-part, since its reduction modulo two vanishes. The ordinary class group then also has zero 2-part there by the preceding equality. The same follows for the narrow class group by the exact sequence from units to real signs, narrow classes and ordinary classes.

Finally each $[U_i]$ lies in the space of square classes defining quadratic extensions unramified at all finite places. This space is Galois-equivariantly dual to the narrow class group modulo two by class field theory. Therefore its good components vanish, proving (2). This argument separates exact orders only. A rank loss at even one binary irreducible factor of $\Phi_m$ charges all of $m$. We use no assertion of equality of the individual character parts inside it.

## 3. From the annihilator to a finite test

For any binary multiple $J(X)$ of $A(X)$ with exponents below $d$, the product of $U_{r_j}$ over the support of $J$ is square, as is every cyclic translate. It follows that the corresponding products of $B_{r_j}\lambda_{r_j}$ have square pairwise products as in (1). Equivalently, the polynomial $(1+X)J(X)$ gives a square product of these factors directly, reducing exponents modulo $d$ and cancelling even repetitions before testing residues. A sparse useful choice when $h\mid w$ is
$$
 J_h=1+X^{d/h}+\cdots+X^{(h-1)d/h},\qquad A\mid J_h .
$$
The supports of its translates are cosets of size $h$. The choice $h=w$ always works. A shorter $h$ can give more conditions.

At an auxiliary prime $\ell\equiv\pm1\bmod p$, replace every individual factor in [the three local tests](individual-collapse.md#3-a-single-prime-forces-a-divisor) by a block product over the corresponding coset. Precisely, test for agreement of all **nonzero** product characters for
$$
 \prod_{i\in I}(x-t_i),\qquad
 \prod_{i\in I}(x-t_i)(v-t_i)\quad(v=\pm1).
$$
Accept when the respective solutions are exactly $\{\pm2\}$ and $\{v\}$. Products with a zero factor impose no condition. Agreement is necessary at failure, since the square roots of the pairwise products are integral. Equivalently over the local field one can factor out the common unit scalar $\delta^h(-\pi_1)^{eh}$, leaving squares of locally integral elements. [blockSigns](ProjectedCollapse.lean) verifies the reduction from a common scalar times squares.

The same displacement must therefore absorb every accepted prime:
$$
 \ell\mid |P Q\Delta|\quad(PQ\text{ even}),\qquad
 \ell\mid |P^2-(2-sc)Q|\quad(PQ\text{ odd}).
$$
For $\ell\mid Q$ in the odd row use the first test at $v=-c$, just as for singleton products. Thus the product and power arguments in [Individual collapse §§4–5](individual-collapse.md#4-transferring-one-test-to-unbounded-powers) apply unchanged except for the final real-sign step.

To recover that step, once $P^2>4|Q|$ every $B_i$ is positive. The real sign word of $U_i$ is then the sign word of $\lambda_i$ plus the constant bit of $\delta(-1)^e$. A nonzero constant word is excluded by (2) since $A(1)=1$. In the odd row check that $(1+X)A$ does not annihilate either sign word of $1\pm\eta_{r_j}$. The polynomials are reciprocal so either convention for cyclic shift gives the same check. This excludes both corrections in the odd row in the examples below. The corrected case with even $P$ and $Q\equiv s\bmod4$ still lies outside this height deduction.

## 4. Three deficient fields

| $p$ | Circular signature rank | Bad orders | $\deg A$ | $h$ | Signature rank after norm |
|---:|---:|---|---:|---:|---:|
|337|162/168|21|96|3|56/56|
|1009|496/504|3, 63|304|9|56/56|
|1021|502/510|255|256|3|170/170|

In each row the lcm of the bad orders is $w$. Thus no nonidentity odd subgroup acts trivially on all the marked characters. The shorter block tests here could also be justified directly by the last column using §1 with the indicated subgroup and the verified norm signatures. This is an independent check of the field step for these examples.

For $p$ and $2p$, take $Q\not\equiv2\bmod4$. The following bounds on $|Q|$ suffice for a witness **for every admissible $P$** when there is no correction, and also with a correction for $4\mid Q$, for odd $P,Q$ or for even $P$ with $Q\equiv-s\bmod4$. These use exactly the height inequalities in [Individual collapse §5](individual-collapse.md#5-an-empty-range-from-the-product).

| $p$ | $\ell$ limit | Accepted / tested | Product bits | $\lvert Q\rvert$ at most |
|---:|---:|---:|---:|---:|
|337|500000|247/247|4298|$2^{19}$|
|1009|3000000|415/415|8273|$2^7$|
|1021|3000000|418/418|8340|$2^7$|

Without any coefficient bound, still with $Q\not\equiv2\bmod4$, the following residue conditions give witnesses at **every $2^a p^j$**, $a\ge0,j\ge1$. The stated rank is the first positive zero of the recurrence modulo the indicated test prime. It has a prime factor outside $6p$, so that prime prevents the displacement from vanishing there after any permitted sampling. For $Q\equiv2\bmod4$ this implication works when the sampling stride exceeds one.

| $p$ | $\ell$ | $P,Q\bmod\ell$ | Rank |
|---:|---:|---:|---:|
|337|673|3, 8|14|
|1009|2017|1, 8|126|
|1021|8167|1, 8|4083|

These examples demonstrate the projection when full signatures fail. We have not attempted to establish novelty of individual indices against all older tests. The unresolved issue for arbitrary coefficients is still a sufficiently strong test for each individual survivor. A fixed displacement product does not grow with the input, and a large bad part can leave too few independent relations.

## 5. Reproduction

The [Python checker](audit-projected.py) computes the signature gcd and annihilator, verifies divisibility of each sparse polynomial, tests all indicated auxiliary primes by packed quadratic characters and checks the bounds and ranks. It additionally checks the first accepted prime of each row using the exact annihilator with the scalar removed. Its [output](audit-projected.txt) gives the counts. The [C++ checker](audit-projected-direct.cpp) independently constructs the cosets by element orders, eliminates the original and normed signature matrices, and checks the first four accepted primes in each row by explicit quadratic-extension arithmetic and direct character products. [Direct results](audit-projected-direct.txt).

The [Lean file](ProjectedCollapse.lean) checks the stated divisor-sum and residue implications. The global class group and unit argument, polynomial rank calculation, local enumerations and height input remain outside that file. Use the build of [Individual collapse](individual-collapse.md#6-checks-and-scope) for the Lean path.

~~~sh
lean ProjectedCollapse.lean
python3 -B audit-projected.py
g++ -O2 -std=c++17 -fsanitize=undefined audit-projected-direct.cpp -o /tmp/check-projected
/tmp/check-projected
~~~
