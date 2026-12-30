# Composite conductors by comparing conjugates

**Computer-assisted proof draft for independent review.** Write $U_0=0$, $U_1=1$ and $U_{j+2}=PU_{j+1}-QU_j$, where $P,Q$ are coprime nonzero integers. Assume the characteristic roots $\alpha,\beta$ are distinct with nontorsion ratio. A witness is a prime outside $P^2-4Q$ which first divides the sequence at the indicated positive index, to odd order.

**Proposed result.** Let $n$ be an odd squarefree composite with $21\le n\le499$, excluding
$$145,183,205,221,301,305,377,407,435,445,473,489.$$
Then every index of the form
$$2^a\prod_{p\mid n}p^{b_p},\qquad a\ge0,\qquad b_p\ge1,$$
has a witness for every such sequence. The 96 successful supports include 81 with two odd primes and 15 with three. The twelve omissions are failures of a sufficient test and remain undecided here. We do not treat the support 15.

**Key idea.** When a prime returns, one linear factor in the real cyclotomic field may have an odd valuation at a place above the largest index prime. At composite conductor the prime need not have a unique place. Choose conjugates that fix every such place. Ratios between their linear factors have even valuations, whatever the unknown parities were. This keeps the [descent at two](half.md) available using only ordinary units in the initial test.

![Four indices in the same inertia group at eleven, giving a quartic at 55](composite-halves.svg)

For example, take $P=1,Q=-2$. The roots are $2,-1$ and $U_5=11$. At 55,
$$ \Phi_{55}(2,-1)=U_{55}/(U_5 U_{11})=11\cdot2971\cdot48912491. $$
At the place over 11 dividing $D_1=-5-2\eta_1$, the factors $D_i$ for $i=1,4,6,9$ all have valuation one. Dividing by $D_1$ cancels this contribution. The new primes in this example are 2971 and 48912491. The drawing illustrates the cancellation only. The proof below asks what would happen if all new prime exponents were even.

## 1. A rational parameter statement

For any odd squarefree composite $n\ge21$ write $q$ for its largest prime factor, $m=n/q$, $d=\varphi(n)/2$, $\zeta=e^{2\pi i/n}$, $\eta_j=\zeta^j+\zeta^{-j}$ and $K=\mathbb Q(\eta_1)$. Index the conjugates by
$$ J=\{1\le j\le n/2:\gcd(j,n)=1\}. $$
For coprime integers $A,B$, $B>0$, put $z=A/B$ and
$$ D_i=A-B\eta_i,\qquad F_n(A,B)=\prod_{j\in J} D_j.$$

For each successful $n$ we get the complete list of rational parameters for which $F_n(A,B)$ has even valuations away from $n$.

| Conductor | Parameters |
|---|---|
| 21 | $-2,-4/3,-1,0,1,2$ |
| All other successful rows | $-2,-1,0,1,2$ |

In particular, apply this at $z=s(P^2/Q-2)$, where $s=1$ for index $n$ and $s=-1$ for index $2n$. The respective homogeneous cyclotomic factors are $Q^d F_n(z,1)$ by pairing inverse roots. Since $\gcd(P,Q)=1$ these equal $F_n(A,B)$ up to sign. No prime of $Q$ divides the factor. At any divisor prime outside $2n$, the ratio has order exactly $n$ or $2n$ respectively by separability, and the valuation in $U_n$ or $U_{2n}$ agrees by cyclotomic factorization. The divisor avoids the discriminant. Two cannot occur, since modulo two a primitive $n$th root has trace neither zero nor one. A failure therefore satisfies the rational parameter hypothesis. The integral centers force a root of unity. At $-4/3$ the two possibilities $P^2/Q=2/3,10/3$ have nonsquare numerator in lowest terms.

Use [sampling](index-reduction.md) for larger exponents. Take $i=n$ or $2n$ according as the target index is odd or even, and divide the target index by $i$ to get the stride $r$. The new coefficients $\alpha^r+\beta^r,Q^r$ remain coprime and the ratio remains nontorsion. The sampled discriminant is $(P^2-4Q)U_r^2$. Thus the sampled witness avoids $U_r$ and valuation is preserved. Its original order $e$ satisfies $e/\gcd(e,r)=i$, whence $e=ri$ since every prime of $r$ divides $i$.

## 2. The ratio test

Assume the norm has even valuations away from $n$. As $\mathcal O_K=\mathbb Z[\eta_1]$, a divisor prime of the norm prescribes the residue $A/B$ of the generator, so exactly one place divides $D_1$ and it has residue degree one. For a prime $p\mid n$, the reduction of $\zeta$ at $p$ has order $n/p$. A trace in the prime field forces the root to be taken to itself or its inverse by Frobenius. Hence $n/p\mid p\pm1$, impossible when $p<q$ since $q>p+1$. Any odd ideal valuation of $D_1$ is therefore above $q$.

Put $H=\{i\in J:i\equiv\pm1\pmod m\}$. The corresponding automorphisms are in inertia at $q$. Indeed choose representatives $1\bmod m$ in the full cyclotomic group. They fix the roots of unity of order $m$ and act trivially on reduction at every prime over $q$. Thus $D_i/D_1$ has **all valuations even** for $i\in H$.

Use the two binary maps of [the prime-conductor argument](half.md). For a dyadic unit $v$ put
$$ L(v)=\frac{\sigma v-v^2}{2v^2}\bmod 2,\qquad \sigma(\zeta)=\zeta^2,$$
in $\mathcal B=\mathcal O_K/2$. For even dyadic valuations first strip off the powers of two locally. Let $N(v)$ be the vector of negative real signs. The tests use addition of these vectors for multiplication or division. Write $[v]=(L(v),N(v))$.

### The unit hypothesis

Use $-1$, $2-\eta_1$ and the following real circular units.

* For $f\mid n$, $f>1$, take $1+\sum_{j=1}^{(r-1)/2}\eta_{jn/f}$ with $3\le r<f$ odd and coprime to $f$.
* For every proper composite divisor $f$ also use $\eta_{(n/f+1)/2}-\eta_{(n/f-1)/2}$. This is a product of two differences of roots of unity whose ratios have orders $f$ and $n$, hence a unit.

The first type is a sine quotient in the field of conductor $f$. Its sign bit at $j\in J$ is $(\lfloor rj/f\rfloor-\lfloor j/f\rfloor)\bmod2$. The second type and $2-\eta_1$ are real products of roots of unity and factors $1-\zeta^k$, hence belong to the circular units as well.

Require that the pairs $[v]$ of the displayed units have rank $d$. Then they span all unit square classes by Dirichlet's theorem. The circular units consequently have odd index in the real units. By Sinnott's index formula for the real circular units this index is the real class number times a nonnegative power of two. In particular $K$ has odd class number. Every element of even valuations is now a unit times a square, and its pair distinguishes its square class. See Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Chapter 8, on circular units and Sinnott's index formula. This step needs only divisibility of the index by the class number.

### Choosing the twist

For a given row of the table use the indicated $\lambda_i$.

| Input | $\lambda_i$ | Center | Code |
|---|---|---|---:|
| $4\mid B$ | 1 | $\infty$ | 2 |
| $A\equiv2\pmod4$ | 1 | matching $\pm2\bmod8$ | 0 |
| $A,B$ odd | $1+c\eta_i$, $c=\pm1$ congruent to $-B/A\bmod4$ | $-c$ | $c$ |
| $4\mid A$ | $\eta_i$ | 0, with the adjustment at 21 below | 3 |

These factors are units except possibly $1+\eta_i$ at $n=3q$. Indeed $1+\eta_i$ is a root of unity times $(1-\zeta^{3i})/(1-\zeta^i)$. The numerator has prime-power conductor only when $n=3q$. In this case its valuation is one at every place over $q$. Also $1-\eta_i$ uses the quotient $(1+\zeta^{3i})/(1+\zeta^i)$ up to a root of unity and sign. The traces are units since $n$ is odd. In every case $\lambda_i/\lambda_1$ has even valuations for $i\in H$.

By reduction modulo four, $L(D_i)=L(\lambda_i)$ up to a constant bit independent of $i$. In code 0 use that $2+\eta_i$ is square by halving the root-of-unity exponent. Therefore
$$ V_i=\frac{D_i\lambda_1}{D_1\lambda_i},\qquad i\in H, $$
has even valuations and $L(V_i)=0$. Its sign vector is computed by trying the $d+1$ initial segments in decreasing trace order for the negative signs of $D_1$. A final segment gives the same ratios after complementing all signs. For each trial permute the signs by multiplication of indices for $D_i$. Discard the trial if any pair $(0,N(V_i))$ lies outside the computed unit span.

For the missing input $B\equiv2\pmod4$ take $V_i=D_i/D_1$. Test the same signs, now with $L(V_i)=\eta_i^2+\eta_1^2$ from $D_i\equiv A-2\eta_i\pmod4$. Require **no** surviving trial. In the remaining rows choose four distinct indices from $H$ and require that the sum of their $N(V_i)$ vanishes for every surviving trial. The product of the four $V_i$ is then square, so writing $a,b,k,f$ for the four traces and $u$ for the product of their $\lambda_i$ gives
$$ Z^2=u(z-a)(z-b)(z-k)(z-f),\qquad Z\in K. \tag{1} $$
This argument needs no generator of an individual prime above $q$.

## 3. Keeping the Kummer coordinates under control

Apply [the dyadic descent](half.md#the-one-digit-calculation) to (1). We give the changes needed at composite conductor. Put
$$
 M=u(f-b)(f-k),\qquad r=u(a-b)(f-k),\qquad t=u(a-k)(f-b).
$$
Then $X=M(z-a)/(z-f)$ and $Y=M(f-a)Z/(z-f)^2$ satisfy $Y^2=X(X-r)(X-t)$. The denominator does not vanish at a rational parameter.

For $i,j$ among the chosen indices, a difference $\eta_i-\eta_j$ is a unit away from the primes $p\mid n$ for which $i\equiv\pm j\pmod{n/p}$. At each such prime it has valuation one at every place above $p$. Indeed the two root differences in the factorization involve exponents $i-j,i+j$. Exactly one can give order $p$. Its valuation is one by total ramification in the $p$th cyclotomic field and unramified base change. Passage to $K$ preserves the valuation since complex conjugation acts nontrivially on the prime-to-$p$ roots, so is outside inertia.

Every chosen difference has valuation one over $q$. To avoid other primes when $n=pq$ and $q\ge11$, use four indices distinct modulo sign at $q$. If $n$ has at least three distinct prime factors, every quartet in $H$ already avoids other primes. To see this, choose representatives all congruent to 1 modulo $m$. Their residues modulo $q$ are distinct by the Chinese remainder theorem. For $p\mid m$, equality modulo $n/p$ is ruled out at $q$, and equality up to a minus sign is ruled out at the odd factor $m/p>1$.

Consequently $r,t,r-t$ have common even valuation over $q$, equal to two or, for the nonunit twist, six. Here $r-t=u(k-b)(f-a)$. Locally scale this common power out of $X,r,t$ and the corresponding power out of $Y$. At every place with unit root differences the three Kummer coordinates $X,X-r,X-t$ have even valuations. For negative valuations they are equal and have even sum. For integral $X$ at most one can be divisible. At a zero coordinate take the product of the other two in its place.

### The collision at 21 and 35

Here $q=7$ and $p=n/7$ is 3 or 5. Up to sign only three nonzero classes are available modulo seven. Choose the indices of $a,b$ equal up to sign there. Choose those of $k,f$ from the other classes, possibly the same one. Now $r$ has positive valuation over $p$ and $t,r-t$ are units there. The Kummer coordinates $X,X-r$ may have odd valuation, but only together, since the third has even valuation by the same argument.

There is just one prime over $p$, generated by $\theta=\eta_3-\eta_4$. Indeed both 3 and 5 have order six modulo seven, so the prime in the full cyclotomic field is unique. The difference criterion gives valuation one there and zero elsewhere. Thus the first two Kummer classes have representatives
$$ (V\theta^e,W\theta^e),\qquad e\in\{0,1\}, $$
with $V,W$ units. Include exactly one extra column in the Kummer calculation, the class pair $(\theta,\theta)$. This correlated parity is used in both the halving criterion and the obstruction for a half.

## 4. The local test and the last center

At every center in the table there is a global point above it. In code 0 the ratios $(2-\eta_i)/(2-\eta_1)$ are square by the sine quotient, and $2+\eta_i$ is square. The other centers give squares in (1) by substitution, taking the leading coefficient at infinity. All needed abscissa differences and ordinates at these centers are dyadic units. Indeed every trace retains degree greater than one modulo two, since $n>3$ is odd, and all traces are distinct there.

For clarity, the [digit calculation and synchronization proof](half.md#the-one-digit-calculation) applies unchanged after the preceding adjustment. Its inputs here are the following.

1. At each real embedding the Kummer coordinate belonging to the smallest root must be positive. Record its sign bit from $N(V),N(W),N(V)+N(W)$ for roots $0,r,t$, respectively, incorporating the common $\theta$ bit when present. Combine this sign vector with the two digits $L$ to form the image of the allowed Kummer classes. Require dimension $2d$, or $2d+1$ in the collision cases. Thus zero digits at a global point force a global half.
2. Use displacement $h=z-z_0$ at finite centers and $1/z$ at infinity. For $h\ne0$ the depth $v_2(h)$ is at least two, and at least three in code 0. For each trace $w$ put $A_w=1/(z_0-w)$ modulo two or $A_w=w$ at infinity. Use $S=\sum_w A_w$, $R_0=(A_a+A_b)(A_f+A_k)$ and $T_0=(A_a+A_k)(A_f+A_b)$.
3. The formal point obtained by subtraction of the center has zero Kummer digits. Successive global halves reduce a common depth until only the first digit remains. For a pair $R,T$ solve $i^2+i=R$, $j^2+j=T$ in $\mathcal B$. The half must have the following two digits compatible with the sign constraint of step 1.
$$
 x=R+T+i^2 L(r)+j^2 L(t),\qquad
 y=T+i^2(1+L(r))+(i+j)^2(1+L(r-t)).
$$
Compatibility means that $(x,y,0)$ belongs to the image from step 1. The obstruction is its class in the quotient.
4. For deep inputs use $(R_0,T_0)$ and require either insolubility or obstruction for every solution. During the descent the choices of signs and of halves at different places must agree. As in [the synchronization argument](half.md#synchronizing-the-local-choices), test rank $3(g-1)$ for the columns of these choices, where $g$ is the dimension of $\ker(b\mapsto b^2+b)$ in $\mathcal B$. Two groups of columns come from changing $i,j$ by elements of the kernel. The third, needed for $g>1$, comes from changes by kernel multiples of $(R_0,T_0)/S^2$ with corresponding solutions $((A_a+A_b)/S,(A_a+A_k)/S)$. Require $S$ invertible whenever this division is used.
5. For depth two require $S$ invertible and solve $b^2+b=S$. If soluble, use $(R_0,T_0)/(1+b)^2$ and require insolubility or obstruction for all choices of $b,i,j$. Changing $b$ uses the same third group of columns. Only after these checks can one exclude a noncentral parameter.

**Why 21 needs a second center.** Code 3 has $z\equiv0\pmod4$. At 21 the depth-two disc actually contains another solution. Direct evaluation gives
$$
 F_{21}(-4,3)=43^2,\quad F_{21}(T,1)=T^6-T^5-6T^4+6T^3+8T^2-8T+1.
$$
By Section 2 this solution supplies a global point on the very same quartic for code 3. Whenever $v_2(z)=2$, take $z_0=-4/3$ instead. Then $z-z_0$ vanishes or has depth at least three. Both centers reduce to zero, so the successful deep test applies unchanged. This is also why the extra rational parameter does not signal a Lucas exception.

All finite centers really do satisfy the norm condition. At $0,1,\pm2$ the factors are units. At $-1$ the factors are units except for the described support above $q$. This proves the parameter classification subject to the finite calculations.

## 5. Checks, scope and sources

Run the two commands below with Python 3.10 or later. They require no packages.

~~~text
python3 composite_halves.py 499
python3 audit_composite_halves.py 499
~~~

Both reproduce [these 108 rows](composite-halves.txt). The [first implementation](composite_halves.py) uses the trace power basis modulo two. It forms the real cyclotomic polynomial by dividing $1+\sum_{j=1}^{(n-1)/2}\eta_j$ by the real cyclotomic polynomials of proper nontrivial divisors, as follows by listing its roots. The [second implementation](audit_composite_halves.py) uses symmetric powers of $\zeta$ with unit exponents. For squarefree conductor these exponents form a basis by the tensor products of the prime-conductor bases. A nonunit exponent divisible by $p$ is eliminated by summing its translates by nonzero multiples of $n/p$ modulo two. This decreases the number of prime divisors shared with $n$. In that basis the equation $b^2+b=S$ can be solved by walking cycles of exponent doubling. The second implementation also computes the digits directly from signed sums and uses separate elimination for the obstruction tests.

Columns are the conductor, then the successful quartet numbers for codes $2,0,1,-1,3$ in order, deep then shallow except for code 0, which has only a deep test. The letter R means the second center at 21. A unit rank stop prints the deficit. Each script tries up to 25 quartets in lexicographic order subject to the conditions of Section 3. At 21 and 35 list the three pairs of indices grouped by absolute residue $1,2,3$ modulo seven. First combine two such pairs, then choose a pair followed by two indices from distinct remaining groups. The proof uses only the successful entries. For example at 21 it uses $(1,8,2,5)$ and $(1,8,2,4)$, and at 33 it uses $(1,2,4,5)$ and $(1,2,4,8)$.

The calculation bounds the **odd squarefree support**, with no bound on the exponents or the coefficients. The ratio argument and conditional test apply at arbitrary odd squarefree composite conductor at least 21. They do not prove that the rank and obstruction tests always succeed. In particular Sinnott's power of two in the circular-unit index is positive from four distinct odd prime factors onward. The full unit-rank hypothesis with these generators cannot then hold. The ratio argument still cancels the exceptional valuations, but a stronger source of square-class information is required.

For the circular-unit index see W. Sinnott, *On the Stickelberger ideal and the circular units of a cyclotomic field*, Annals of Mathematics **108** (1978), 107–134. For the underlying formal group and two-descent see Silverman, *The Arithmetic of Elliptic Curves*, Chapters IV and X. The arithmetic and programs need independent external review. This extension has no Lean certification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments, computations and writing.
