# Two primes can detect together what neither sees alone

**Proof draft for review.** At 7 and at 13 doubling already visits every nonzero residue up to sign. At $91=7\cdot13$ doubling has three orbits. The relative position within the two cycles carries information lost on projection to either prime. We use this information to force a first divisor of odd valuation, with no class number hypothesis. The argument uses the [polarization draft](polarization.md) and does not require real roots.

![At 91, signs counted over the three doubling orbits give different parities.](joint-signs.svg)

## 1. A sufficient condition

Use coprime nonzero integers $P,Q$, $\Delta=P^2-4Q\ne0$, nontorsion root ratio, $U_0=0,U_1=1$, $U_{k+2}=PU_{k+1}-QU_k$. A witness at $n$ is a prime outside $\Delta$ dividing $U_n$ to odd order for the first time.

Take odd squarefree $N>30$ and any divisor $D>1$ coprime to three. Write $m=N/D$ and $G=(\mathbb Z/D)^\times/\{\pm1\}$. Choose a nontrivial character $\chi:G\to\overline{\mathbb F}_2^\times$ of conductor $D$. This means that it is nontrivial on the image of each individual prime factor's unit group under the Chinese remainder decomposition. Suppose
$$
  \chi(2)=1,\qquad
  \sum_{\substack{D/3<a<D/2\\(a,D)=1}}\chi(a)\ne0.
$$
There is a witness at **both $N$ and $2N$** in either case below.

* **Odd $P,Q$ with $Q\equiv5,7\bmod8$.** Require $\chi(r)\ne1$ at every prime $r\mid m$ other than three.
* **$4\parallel Q$.** For the largest prime $q\mid N$ require either $q\mid D$ or that $N/q$ divide neither $q-1$ nor $q+1$. No restriction on the values $\chi(r)$ is needed.

The character may have any odd order. Its conductor can use all the prime factors other than three. In the odd case the exponents of primes other than two and three may then be raised arbitrarily by [sampling](index-reduction.md). Indeed the stride $l$ is odd and prime to three, so $Q^l\equiv Q\bmod8$ and the companion term $V_l$ is odd by the period $0,1,1$ modulo two. This last extension is specific to the odd case.

**Examples.** Write $\omega^2+\omega+1=0$ over the binary field. At $D=91$ take
$$
 \chi(a)=\omega^{\log_3(a\bmod7)+\log_2(a\bmod13)} .
$$
The logs are taken in the respective prime fields and the exponents read modulo three. The three counts for exponents $0,1,2$ are $4,5,3$, so the sum is $\omega+\omega^2=1$. At $D=1729=7\cdot13\cdot19$ use primitive roots $3,2,2$ and weights $1,2,2$ respectively. The counts are $68,71,77$. All three individual doubling quotients are trivial. In the odd case each example allows any number of extra primes from two thirds of the invertible classes modulo $D$, and three is optional. For instance $N=5\cdot91$ works since $\chi(5)=\omega^2$. The criterion also applies to $(P,Q)=(1,-1)$, for which stronger results are available.

## 2. Reading a character at two

Let $K=\mathbb Q(\zeta_D)^+$, $\xi_a=\zeta_D^a+\zeta_D^{-a}$ and write $[a]$ for the index automorphism in $G$. Define the binary linear functional
$$
 \Lambda\left(\sum_{a\in G}t_a\xi_a\right)=\sum_{a\in G}t_a\chi(a)
                  \quad\text{on }\mathcal O_K/2 .
$$
The indicated traces form a basis. In the full cyclotomic field, the primitive powers form an integral basis by tensoring the bases of nonidentity powers for each prime conductor. Indeed these products generate the full ring $\mathbb Z[\zeta_D]$ and have the correct cardinality. Pairing inverses gives the real basis. We have $\Lambda([a]t)=\chi(a)\Lambda(t)$.

For any class represented by $x\equiv1+4t\bmod8$ at all dyadic places, set $L(x)=\Lambda(t)$. This is additive on products and depends only on the square class. In fact a square ratio has square root congruent to one modulo two, since two is unramified and the residue rings are fields locally. Squaring $1+2v$ adds $v^2+v$ to the digit, killed by $\Lambda$ since Frobenius acts by $[2]$. The digit uses the product of all dyadic residue fields, canonically $\mathcal O_K/2$.

Put $u=1+\xi_1=E_3(\zeta_D)$, a unit since $(3,D)=1$, and
$$
 R=\sum_{\substack{D/3<a<D/2\\(a,D)=1}} [a]\quad\text{in }\mathbb F_2[G].
$$
Its entries record the negative embeddings of $u$. Extend $\chi$ linearly to the group ring. The two digits needed later satisfy
$$
             \Lambda(\xi_1)=1,\qquad
             \Lambda(1/(1+\xi_1))=\chi(3)\chi(R).
$$
For the second identity put $z=\zeta_D$ modulo two. Then
$$
 T(z)=\frac1{1+z+z^{-1}}=\frac1{1+z}+\frac1{1+z^3}
     =\sum_{D/3<j<D/2}\xi_{3j}.
$$
Indeed $1/(1+z)$ is the sum of $z^k$ over odd $1\le k<D$. At $z^{3j}$ the combined parity is $\lfloor3j/D\rfloor\bmod2$ for $1\le j<D/2$, with equal inverse coefficient. If $j$ is a nonunit then $\xi_{3j}$ is fixed by the unit group at a prime dividing $(j,D)$. Primitivity of $\chi$ therefore gives $\Lambda(\xi_{3j})=0$. This avoids an independence assumption on nonprimitive powers.

## 3. Why unramified classes have zero reading

Use additive notation for square classes. Suppose $x$ gives a possibly trivial quadratic character unramified at every finite place and has a digit as above. Hilbert reciprocity on $u$ and every conjugate of $x$ gives $Rx$ totally positive, since units pair trivially with unramified characters at the finite places and the negative real places of $u$ are exactly the terms of $R$. Thus $Rx$ defines a character on the ordinary ideal class group modulo doubles.

Take $g\in G$ with $\chi(g)\ne1$. Apply [polarization, §1](polarization.md#1-the-statement) to $u$, using the difference between the sign bits at the identity and at $g$. This kills $-1$ and every unit class becoming square over $\mathbb Q(i,\zeta_D)$, since these classes are invariant. The row is $(1+g)R^*$, where $*$ inverts group elements. Thus $(1+g)^3R^*$ kills the ordinary class group modulo doubles. On its dual this says $(1+g)^3R$ kills ordinary characters, since the involution sends $1+g$ to $g^{-1}(1+g)$. Consequently
$$
                (1+g)^3R^2x=0.
$$
Applying $L$ yields $(1+\chi(g))^3\chi(R)^2 L(x)=0$, hence **$L(x)=0$**. This uses both the real and the finite information, with no sign assumption on $x$.

## 4. Failure would give a nonzero reading

Set $s=1,-1$ for $N,2N$ respectively, $\eta=\zeta_N+\zeta_N^{-1}$ and $B=P^2-2Q-sQ\eta$. In the odd case take $c=\pm1$ congruent to $sQ\bmod4$ and set $Y=B/((-scQ)(1+c\eta))$. In the other case set $Y=B$. At two we have
$$
       Y\equiv1+4T(\zeta_N)\quad\text{or}\quad Y\equiv1+4\eta\pmod8
$$
respectively. In the first case $(P^2-2Q+scQ)/(-scQ)$ has valuation exactly two and $1+c\eta$ is a dyadic unit since $N>3$. In the second case $P$ is odd and $4\parallel Q$.

Put $Z=N_{\mathbb Q(\zeta_N)^+/K}(Y)$, with $\zeta_D=\zeta_N^m$. Under failure we can choose $j\in G$ with $\chi(j)\ne1$ such that $x=j(Z)/Z$ is unramified at all finite places. Here are the details.

* By the [block argument](block-dichotomy.md#1-the-dichotomy), valuations of $B$ away from two and $q$ are even. A factor over $q$ requires $N/q\mid q\pm1$ by the order calculation. The reference $1+c\eta$ can vanish at an odd prime only if the reduced root has order dividing six, requiring $N=3q$ and that prime equal to $q$. Rational scalars cancel in the ratio.
* If $q\mid D$, take $j$ in the image of the local unit group at $q$ with $\chi(j)\ne1$. This is inertia at $q$ and fixes every prime over $q$ since $K/\mathbb Q$ is abelian. Thus even the exceptional valuations cancel. If $q\nmid D$, the order condition is excluded in both cases, in the odd case because $\chi(q)\ne1$. The reference exception is impossible as well, so any $j$ with $\chi(j)\ne1$ works.
* Norms preserve even valuations and $x$ is one modulo four at two, giving the asserted unramifiedness there by the polynomial $X^2+X-(x-1)/4$.

Finally the first digit of a norm is the trace of that digit. In the odd case the [lift sum in §2](odd-blocks.md#2-the-digit-as-a-product-of-differences) applies with $D$ in place of a prime, as the calculation uses only $(D,3m)=1$. It gives
$$
 L(Z)=\chi(3)^{-\mathbf1_{3\mid m}}
       \prod_{\substack{r\mid m,\ r\ \mathrm{prime}\\r\ne3}}
             (1+\chi(r)^{-1})\ \chi(3)\chi(R).
$$
Indeed inclusion-exclusion over the primes in $m$ sums $T$ over roots of $X^{m/d}=\zeta_D^{1/d}$ for each $d\mid m$. Logarithmic differentiation gives $T(\zeta_D^{1/d})$ if $3\nmid m/d$ and zero otherwise. In the even case the same lift sum for $\eta$ leaves only $d=m$, so $L(Z)=\chi(m)^{-1}$. In both cases $L(x)=(1+\chi(j))L(Z)\ne0$, contradicting §3.

## 5. Keeping extra factors when the character is one

In the odd case, let $\theta:G\to A$ be any homomorphism to a finite abelian group of power-of-two order with $\theta(2)=1$. Keep the same hypotheses on $\chi$ at $D$ but replace the extra prime condition by
$$
 \prod_{\substack{r\mid m,\ r\ \mathrm{prime}\\r\ne3,\ \chi(r)=1}}
                 (1+[\theta(r)])\ne0\qquad\text{in }\mathbb F_2[A].
$$
Here brackets mean group basis elements. If $A$ is elementary abelian, this holds exactly when the listed elements of $A$ are linearly independent over the binary field, by expanding over subsets. If $A$ is cyclic of order $b$, this holds exactly when the sum of the indices $[A:\langle\theta(r)\rangle]$ over the listed primes is less than $b$. Indeed a generator $z$ gives the ring $\mathbb F_2[z]/(1+z)^b$, and $1+z^j$ has multiplicity $\gcd(j,b)$ truncated at $b$.

To see the extension, replace each occurrence of $\chi(a)$ in the calculation by $\rho(a)=\chi(a)[\theta(a)]$ in $\overline{\mathbb F}_2[A]$. Every element of nonzero coefficient sum is invertible. Its sufficiently large power of two is a nonzero scalar by Frobenius. Thus $1+\rho(g)$ and $1+\rho(j)$ are units for the choices in §§3–4, as is $\rho(R)$. The imprimitive terms in §2 still vanish since at every conductor prime some local multiplier acts by a value whose difference from one is invertible. In §4 an omitted $q$ congruent to $\pm1$ modulo $D$ would make the product zero, so the order exclusion persists. Each factor with $\chi(r)\ne1$ is a unit. Every remaining factor is $1+[\theta(r)^{-1}]$, differing from the displayed factor by a unit. Hence $L(x)$ is still nonzero. No division by a nonzero nonunit is used.

For instance, at $D=1729$ use the quadratic Jacobi character $(\cdot/1729)$ with values in the abstract group of order two. It kills $-1$ and two. Here $\chi(11)=1$ but $(11/1729)=-1$. Thus $11$ may be added to the support alongside any number of primes where $\chi$ is nontrivial. Its exponent is arbitrary too.

## 6. A blind spot of the entire test

At $N=655=5\cdot131$ the order of two modulo 5 is four and modulo 131 is 130. For the latter check the exponents 65, 26 and 10. Hence its order modulo 655 is 260, and $2^{130}$ is minus one at 5 and plus one at 131. No power is simultaneously minus one at both primes. Its order modulo signs is therefore 260, the whole group. Every divisor inherits this transitivity, so no nontrivial character as in §1 exists. This is a limitation of the method, without any implication of an actual missing witness.

**Limits and checks.** No conclusion follows if the only odd-order character trivial on doubling is trivial, or if all the relevant sign sums vanish. This does not cover all coefficient classes. Run **python3 audit_joint_signs.py** to verify the examples and the folded digit and both lift sums by direct polynomial inversion modulo $\Phi_N$ over the binary field at $N=91,273,455,1365,1729,19019$. A [second implementation](audit_joint_projection.py) evaluates these examples in binary group rings. These check finite identities only. The number-field arguments, including the polarization input, require independent review. No Lean certification or priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted in the mathematics, checks and writing.
