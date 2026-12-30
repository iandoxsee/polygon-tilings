# A fourth-power test on the full doubling quotient

**Proof draft.** At $2321=11\cdot211$ the ten doubling orbits fall into five pairs. The two entries of each pair are equal. Adding them modulo two loses the entire signal, as does evaluating at every odd-order character. Retaining the ten entries imposes a stronger condition. Under failure a certain binary row must be unchanged by moving four steps. Here it changes.

![At 2321 the row repeats after five steps, but a shift by four changes it.](fourth-powers.svg)

## 1. The test

Use $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$, with coprime nonzero integer coefficients, $\Delta=P^2-4Q\ne0$ and nontorsion root ratio. A witness is a prime outside $\Delta$ first dividing at the specified index and to odd order. Both signs of $\Delta$ are allowed.

Take $N>30$ odd and squarefree. Choose **any** $D>1$ dividing $N$ with $3\nmid D$, including $D=N/\gcd(3,N)$. Put $m=N/D$, $q$ the largest prime dividing $N$, and
$$
 G=(\mathbb Z/D)^\times/\{\pm1\},\qquad
 B=G/\langle 2\rangle,\qquad A=\mathbb F_2[B].
$$
Use $[i]$ for the basis element in $A$ indexed by the class of $i$. Thus addition cancels equal indices in pairs, and multiplication uses $[i][j]=[ij]$.

For any positive odd $a$ prime to $D$, form the row
$$
 R_a=\sum_{\substack{1\le i<D/2\\(i,D)=1}}
            \lfloor ai/D\rfloor [i].
$$
For the second row put $\xi_i=\zeta_D^i+\zeta_D^{-i}$. Write $1/(1+\xi_1)$ modulo two in the real integral basis $\xi_i$ indexed by $G$, then replace $\xi_i$ by $[i]$. Call this row $T$. Section 3 gives a calculation using just residues.

Define $W_a$ for the following two coefficient classes.
$$
 W_a=\begin{cases}
 R_a^2\,T\displaystyle\prod_{\substack{r\mid m,\ r\ {\rm prime}\\ r\ne3}}
                 (1+[r]^{-1}), & P,Q\text{ odd},\quad Q\equiv5,7\bmod8,\\
 R_a^2,&4\parallel Q.
 \end{cases}
$$

**Proposition.** Suppose $N/q$ divides neither $q-1$ nor $q+1$. If for some $a$ the support of $W_a$ is **not a union of cosets of $B^4$**, there is a witness at both $N$ and $2N$. Here $B^4$ is the subgroup of fourth powers. Thus even on a large quotient, failure would force every row to depend only on the quotient of exponent at most four.

More generally, if a witness is missing then
$$
 (1+[g])^2(1+[h])(1+[j])W_a=0                     \tag{1}
$$
for all $g,h\in G$ and the following choices of $j$.

* If $N/q$ divides neither $q-1$ nor $q+1$, take all $j\in G$.
* If $q\mid D$, one can always take every $j$ represented by a unit congruent to one modulo $D/q$. This includes every $j$ when $D=q$.

Indeed $g=h=j$ gives $(1+[j]^4)W_a=0$. In the second case this asserts invariance under fourth powers of the indicated subgroup. The argument below gives a further test even when $q$ can return.

### The exact shape left by the mixed differences

When all $j$ are permitted, (1) can be stronger than simply checking fourth powers. Write
$$
 B/B^4\simeq C_4^s\times C_2^t.
$$
Expand each coordinate of order four as $x_i+2y_i$ in the range zero to three. Append the order-two coordinates to $x$, giving $x\in\mathbb F_2^{s+t}$ and $y\in\mathbb F_2^s$. Every possible coefficient function satisfying (1) has the form
$$
      f(x)+\sum_{i=1}^s y_i\,\ell_i(x),
$$
where $f$ is arbitrary and each $\ell_i$ is affine linear over the binary field. Thus at most $2^{s+t}+s(1+s+t)$ binary parameters survive, for fixed $s,t$ regardless of the size of $B$. This describes exactly the solutions of (1) for an individual row. It does not say all these functions arise from Lucas sequences.

Indeed fourth-power invariance gives the stated coordinates. Since $(1+[g])^2=1+[g^2]$, the difference of the row under translation by any square has every second difference zero by (1). Such a function is a constant plus a homomorphism to the binary field, since its first differences are constant. In particular it depends only on $x$ and is affine linear there. Translation by the square of the $i$-th generator flips just $y_i$, so summing these differences from $y=0$ gives the formula. Conversely every square translation just flips a fixed subset of the $y_i$, giving an affine linear difference as required.

### A test at every support, including a returning largest prime

Take $D=N/\gcd(3,N)$ so that $q\mid D$. If $N/q\mid q\pm1$ there is still a comparison on the **whole** doubling quotient, after quotienting out at most one involution. Let $C\subseteq B$ be the image of the local unit group at $q$ used in (1). It is cyclic. For $D=q$ all $j$ are already allowed. Otherwise define $\bar B=B$ if $|C|$ is odd. If $|C|$ is even, form $\bar B$ by dividing $B$ by the unique subgroup of order two in $C$. Write $\bar W_a$ for the projected row, adding entries modulo two over each fiber.

Under failure the projected row satisfies, for all $\bar g,\bar h\in\bar B$,
$$
       (1+\bar g)^2(1+\bar h)\bar W_a=0.                  \tag{2}
$$
In particular it is invariant under all fourth powers in $\bar B$. In coordinates on $\bar B/\bar B^4$ as above, it even has the form $f(x)+\sum_i c_i y_i$ for constants $c_i$, since differences by squares are constant. This applies without deciding whether the largest prime actually divides the Lucas term. The same conclusion holds for any $D$ with $q\mid D$ and $D>q$ when $N/q\mid q\pm1$.

To see this, let $H=(1+[g])^2(1+[h])W_a$. Equation (1) makes $H$ invariant under $C$. If $|C|$ is even, equal entries thus cancel in pairs on projection to $\bar B$, giving (2). If $|C|$ is odd we also use the fact that $R_a$ projects to zero on $B/C$. Indeed write $d=D/q>1$. The norm of the unit $E_a(\zeta_D)$ of §2 to the real field at $d$ is
$$
                 E_a(\zeta_d)/E_a(\zeta_d^{1/q})=1,
$$
where $1/q$ in the exponent denotes the inverse modulo $d$. Multiplying over all $q$ roots of $X^q=\zeta_d$ gives the numerator since $q\nmid a$, and omitting the one root of order $d$ gives the denominator. The ratio is one because $q\equiv\pm1\bmod d$ and inversion preserves $E_a$. Consequently the sign row sums to zero on every inertia coset, and this remains true after projection to $B/C$. So does $H$, which contains the factor $R_a^2$. Each coset has odd size, and a constant with zero sum there must be zero. This proves (2).

For $N=D=31\cdot61$ the orders of $B,C$ are $15,5$. For $N=D=31\cdot311$ they are $30,10$ and the class of $201$ generates the subgroup of order two in $C$. In both cases the [calculation](audit_fourth_powers.py) gives a row $\bar W_3$ in the odd case that changes under translation by $[3]^4$. This also forces the corresponding $4\parallel Q$ row to change. Thus the possible return of the largest prime does not block the test in these examples.

## 2. Proof of the proposition

The two inputs are the [dyadic calculation for joint signs](joint-signs.md#4-failure-would-give-a-nonzero-reading) and the [polarization argument](polarization.md#1-the-statement). We give the changes because the group ring can have nonzero elements whose square vanishes.

Put $K=\mathbb Q(\zeta_D)^+$. For $x\in K^\times$ congruent to one modulo four at all dyadic places, write $x\equiv1+4t\bmod8$. Define $L(x)$ by expanding $t\in\mathcal O_K/2$ in the indicated basis and projecting to $A$. This is additive on products, equivariant for $G$, and well defined on the square classes so represented. Indeed a square ratio has local square root congruent to one modulo two. Its digit is $v^2+v$ for some residue $v$, whose image vanishes since Frobenius acts by doubling. No diagonalization is required.

Use $\eta=\zeta_N+\zeta_N^{-1}$, $\zeta_D=\zeta_N^m$ and $F=P^2-2Q-sQ\eta$, with $s=1,-1$ at $N,2N$ respectively. In the odd case put $c=\pm1$ congruent to $sQ\bmod4$ and $Y=F/((-scQ)(1+c\eta))$. In the other case put $Y=F$. At two the digits $(Y-1)/4\bmod2$ are $1/(1+\eta)$ and $\eta$ respectively by direct reduction. Take $Z=N_{\mathbb Q(\zeta_N)^+/K}(Y)$. The digit of a norm is the trace of the digit. By [summing over the primitive lifts](odd-blocks.md#2-the-digit-as-a-product-of-differences),
$$
 L(Z)=\begin{cases}
 [3]^{-{\bf1}_{3\mid m}} T\prod_{r\mid m,\ r\ {\rm prime},\ r\ne3}
          (1+[r]^{-1}) &\text{in the odd case},\\
 [m]^{-1}&\text{if }4\parallel Q.
 \end{cases}
$$
In particular $R_a^2L(Z)$ is a translate of $W_a$.

Under failure the square class $x=j(Z)/Z$ is unramified at all finite places for the permitted $j$. Indeed the [block argument](block-dichotomy.md#1-the-dichotomy) gives even valuations for $F$ away from $2,q$. A prime over $q$ can occur only if $N/q\mid q\pm1$. A nonunit reference factor $1+c\eta$ at an odd prime requires $N=3q$ and that prime equal to $q$, by the order after reduction. In this case $N/q=3$ divides one of $q\pm1$. If $q\mid D$ the prescribed subgroup is inertia at $q$, fixing all places there, so these valuations cancel in the ratio. Rational scalars cancel as well. At two, congruence to one modulo four suffices by the polynomial $X^2+X-(x-1)/4$.

To explain the sign step, temporarily use $R_a$ in $\mathbb F_2[G]$ before projection. It records the negative real embeddings of
$$
 u=\zeta_D^{(1-a)/2}(1-\zeta_D^a)/(1-\zeta_D)
$$
by the sine quotient. Hilbert reciprocity with $u$ and every conjugate of $x$ makes $R_ax$ totally positive, writing square classes additively. All finite contributions vanish since $u$ is a unit and $x$ is unramified there. Thus $R_ax$ represents an ordinary ideal class character. The difference of the signs at the identity and $h$ kills every unit class becoming square over $\mathbb Q(i,\zeta_D)$ since those classes are invariant. Its polarization row is $(1+h)R_a^*$, where $*$ reverses indices. By polarization $(1+g)^2(1+h)R_a^*$ kills the ordinary ideal class group modulo doubles. Passing to the dual reverses indices, changing the factors outside $R_a$ by units. Applying this to $R_ax$ gives
$$
 (1+g)^2(1+h)R_a^2 x=0.
$$
Now apply $L$ and use $L(x)=(1+[j])L(Z)$. Cancelling a basis element gives (1).

## 3. Why the digit can supply its own signs

We have the exact identity
$$
                    T^2=[3]^2R_3^2.
$$
Thus at $a=3$ in the odd case one can use the cube of the digit, multiplied by the displayed extra prime factors, up to translation. At $4\parallel Q$ its square suffices whenever it violates the required invariance. The flexibility to take other $a$ matters when $T^2=0$.

Here is a direct calculation of $T$. In characteristic two the [folded identity](joint-signs.md#2-reading-a-character-at-two) gives
$$
 \frac1{1+\xi_1}=\sum_{D/3<j<D/2}\xi_{3j}.
$$
It follows by expanding $1/(1+z)+1/(1+z^3)$ at $z=\zeta_D$. The terms with $j$ coprime to $D$ give $[3]R_3$. For each remaining $j$ put $d=\gcd(j,D)$ and $f=D/d$. Its contribution before projection is the sum of all classes in $G$ reducing to $\pm 3j\bmod f$.

Indeed sum $\zeta_D^i$ over unit $i$ congruent to $3j\bmod f$. Inclusion-exclusion at primes of $d$ leaves only indices divisible by all of $d$ since every other sum is a complete fiber of order greater than one. The remaining index is $3j\bmod D$, with coefficient one modulo two. Adding the inverse powers proves the formula. These primitive trace powers form an integral basis because the nonidentity powers at each prime conductor give a basis, their products generate the full cyclotomic ring, and conjugation pairs opposite powers.

Each of the extra contributions is a coset sum for a subgroup of order $\varphi(d)$ in $G$. This order is even, so its square in the binary group ring vanishes. Squaring is additive and respects projection to $A$. This proves the identity, including cases where $T$ itself differs from $[3]R_3$.

## 4. When every odd-order evaluation vanishes

Here are four examples with $N=D$. Write $B$ cyclic of order $b$ generated by the indicated residue $v$. A set in the last column lists exponents of $[v]$.

| $D$ | $b$ | $v$ | $a$ | Support of $R_a^2 T$ |
|---:|---:|---:|---:|:---|
| $13\cdot41=533$ | 8 | 3 | 3 | 0, 2, 3, 5 |
| $13\cdot73=949$ | 12 | 5 | 3 | 0, 2, 3, 5, 6, 8, 9, 11 |
| $13\cdot97=1261$ | 12 | 5 | 5 | 0, 4, 6, 10 |
| $11\cdot211=2321$ | 10 | 13 | 5 | 2, 4, 7, 9 |

In each case adding four changes the support and the largest prime is neither $1$ nor $-1$ modulo the other. These rows therefore work in the odd case and also at $4\parallel Q$, since invariance of $R_a^2$ would imply invariance of its product with $T$. All four digits vanish on projection to the maximal odd-order quotient. In the last two examples even $T^2$ vanishes. At $2321$ the supports of $T$ and $R_5^2$ are respectively $\{0,1,3,5,6,8\}$ and $\{2,4,6,8\}$. Both individual prime doubling quotients are trivial. The nonzero product supplies information lost by each reduction.

**Unbounded extensions.** For the last three rows let $e=3,3,5$ respectively. Allow any number of additional distinct primes $r$ not dividing $6D$ with
$$
                 [r]^{b/e}\ne1\quad\text{in }B .
$$
These occupy $2/3,2/3,4/5$ of the respective unit classes. In all four rows three can be included independently. The order exclusion for the largest prime persists. If outside $D$, it cannot be $\pm1$ modulo $D$, and if inside $D$ the same obstruction from the other original prime remains.

To verify the odd case let $J=B^4$ of odd prime order $e$ and $z=[v]^4$. The nonzero vector $(1+z)R_a^2T$ has coefficient sum zero on each $J$-coset. These vectors form a translation-invariant space. Each allowed $[r]$ generates a subgroup containing $J$. A vector killed by $1+[r]^{-1}$ is constant on every $J$-coset, hence zero on this space since $e$ is odd. Thus all the added factors act injectively there and the difference survives. For $4\parallel Q$ the added factors do not enter $W_a$.

Finally, in the odd case [sampling](index-reduction.md) permits arbitrary positive exponents on every included prime other than two and three. The stride $l$ is odd and prime to three, so $Q^l\equiv Q\bmod8$ and $V_l$ is odd. No such claim about exponents is made here for $4\parallel Q$.

**Verification and limits.** Run **python3 audit_fourth_powers.py** with SymPy. The [check](audit_fourth_powers.py) uses polynomial inversion and binary elimination independently of the folded formula. It also computes dimensions directly from the mixed differences, obtaining $10,12,7,4$ respectively on $C_4^2,C_4\times C_2^2,C_8\times C_2,C_3\times C_4$. These are finite calculations. The number-field argument relies on the polarization draft and needs independent review. No Lean certification or priority claim is made. A quotient of exponent dividing four makes the single-shift comparison vacuous, although mixed differences can still impose restrictions. Invariance is only a necessary condition for failure. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, checks and writing.
