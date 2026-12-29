# A fixed list of local tests can miss the obstruction

**Proof draft for independent review.** At a complex-root return, an old prime $q$ can leave a particularly simple question. Is the integer $-C/q$ a square, where $C$ is the cyclotomic factor? We give examples in which its sign, any prescribed finite set of local square tests, and the [returning-angle tests](return-digits.md) all allow a square. One additional prime detects the failure immediately. This identifies information lost when the prime factors of a Lucas value are replaced by a single sign.

## Statement

Fix $q=3623$. Given **any finite set of primes** $S$ and **any** $B\ge2$, there are infinitely many pairs of coprime positive integers $P,Q$ with $\Delta=P^2-4Q<0$, non-torsion root ratio, and $P$ even, with the following properties. Use the roots $\alpha,\beta=\sqrt Q\exp(\pm i\theta)$ with $0<\theta<\pi/2$, $U_j=(\alpha^j-\beta^j)/(\alpha-\beta)$ and $V_j=\alpha^j+\beta^j$.

* The first index of $q$ is $H=4$, with $q\nmid Q\Delta$. Every prime of $PQ\Delta$ is a square modulo $q$.
* At **every** $b\ge1$ put
$$
 n_b=4q^b,\qquad C_b=\Phi_{n_b}(\alpha,\beta)
      =\frac{V_{2q^b}}{V_{2q^{b-1}}},\qquad N_b=-C_b/q .
$$
Then $N_b$ is an integer and a square in $\mathbb Q_\ell$ at every $\ell\in S\cup\{2,q\}$. This also holds at every prime of $PQ\Delta$.
* For $1\le b\le B$, $N_b>0$. All the angular sign requirements in [the two digit tests](return-digits.md) hold through these samples, as detailed below. Yet $|4\theta-\pi|>\pi/20$. In particular the bound $q^{b-1}|4\theta-\pi|<\pi/(2R)$ with $R=(q+1)/8=453$ fails even at $b=2$.
* There is one auxiliary prime $L$ outside the prescribed set at which **every** $N_b$ is a nonsquare. Consequently every $n_b$ has a prime outside $\Delta$ first dividing $U$ there to odd valuation.

The order of quantifiers matters. The coefficients depend on $S,B$. We do not produce a single fixed sequence that imitates the angular pattern indefinitely. The numerical sufficient conditions of the digit tests fail for this pair $q,H$. We show that their **underlying sign information** is insufficient on its own here.

![Two alternating angles keep the digits away from zero. One auxiliary prime separates an apparent square from a genuine one.](finite-tests.svg)

## 1. Make the signs repeat

The idea is to perturb $\pi/4$ by a small angle **fixed** under multiplication by $q$ modulo $2\pi$. Take
$$
 \theta_*=\frac{\pi}{4}+\frac{24\pi}{1811},\qquad
 q^i\theta_*\equiv(-1)^i\frac\pi4+\frac{24\pi}{1811}\pmod{2\pi}.
$$
Indeed $q\equiv-1\bmod8$ and $q-1=2\cdot1811$. We use this rational multiple of $\pi$ only as a target. Choose actual coefficients so that $|\theta-\theta_*|<10^{-6}\pi q^{-B}$.

Here are all the sign checks. At $H=4$, the only allowed sampling divisor of $H$ in the digit tests is one. The slope set is $D=\{1,3,151,453,1811\}$, the odd divisors of the two half-neighbors. For $d$ in the indicated order,
$$
 24d\bmod3622=24,\ 72,\ 2,\ 6,\ 0 .
$$
Thus $d q^i\theta_*$ is in the same open quadrant as $(-1)^i d\pi/4$. The signs agree with those prescribed by reduction at $q$ when $P$ is a square unit there and $P^2=2Q\bmod q$, as arranged below. Indeed $W=\alpha^4=\beta^4=-Q^2$ in the residue field has symbol $-1$. At $d=1,3$ the pairs $(U_d,V_d)$ reduce to $(1,P),(Q,-PQ)$, with $Q$ a square. Adding four multiplies both coordinates by $W$. Raising the roots to $q^i$ interchanges them for odd $i$ as $\Delta\equiv-P^2$, changing just the $U$ sign.

Write $4q^i\theta=a_i\pi+\delta_i$ using the nearest integer $a_i$. At the target $a_i$ is odd and $\delta_i=96\pi/1811$. For $r=1,3,151,453$, the divisors of $R$, we have
$$
 96r\bmod3622=96,\ 288,\ 8,\ 24 .
$$
Hence $r\delta_i$ is in the first quadrant modulo $2\pi$, as required by both $V_{4r q^i}$ and $U_{4r q^i}/U_{4q^i}$. This even holds for $r\mid2R$. At the target the integer part in the digit argument is $24$ since $R\delta_i/\pi=24+24/1811$, with jump $48$. Finally $\cos(2q^i\theta_*)$ has sign $(-1)^{i+1}$, making each $C_b$ negative. All these strict signs persist for $i\le B$ under the stated perturbation. The largest displacement for a slope is at most $1811\cdot10^{-6}\pi$, and for a divisor of $2R$ it is at most $4r\cdot10^{-6}\pi$, smaller than the displayed margins even for the doubled entries.

## 2. Arrange the arithmetic independently of the angle

Choose an auxiliary prime $L\notin S\cup\{2,q\}$ such that
$$
 L\equiv5\bmod12,\qquad (L/q)=-1 .
$$
Such primes exist by the Chinese remainder theorem and Dirichlet's theorem. Then $(3/L)=(q/L)=-1$. We use the following parametrization with distinct large odd primes $u,v$ and an integer $c$.
$$
 z=2uv,\quad A=u^2+v^2,\quad D_0=u^2-v^2,\quad
 P=2z,\quad Q=A^2+q c^2,\quad -\Delta=4(D_0^2+q c^2).
$$
Choose $u\equiv1545,\ v\equiv1\bmod q$. Both residues are squares. Then $A/z\equiv1544,\ D_0/z\equiv1$ and $1544^2\equiv2\bmod q$. This gives $P^2\equiv2Q\bmod q$, so $q$ first divides at four by $U_3=P^2-Q$ and $U_4=P(P^2-2Q)$.

We will impose $\gcd(c,AD_0)=1$ and $\gcd(Q,P)=1$. Every odd prime $\ell$ of $Q\Delta$ then has $-q$ as a nonzero square modulo $\ell$, since neither sum of squares with coefficient $q$ has a common factor in its two inputs, and $q\nmid Q\Delta$. Thus $(\ell/q)=1$ by reciprocity. The primes of $P$ pass as well, including two.

At each further odd prime $\ell\in S\cup\{L\}$ other than $q$ we prescribe the units $r=u/v$ and $w=c/z$ in its residue field. Write $a=(r+r^{-1})/2$, so $Q/z^2=a^2+qw^2$.

1. At $L$ take $r=1$ and $w^2=1/(3q)$. Then $P^2=3Q$ and $L\mid V_3$.
2. At $\ell\in S$ with $(\ell/q)=1$ take $r=1$, $w^2=-1/q$. Thus $\ell\mid Q$.
3. At $\ell\in S$ with $(\ell/q)=-1$ arrange $Q/z^2=2$, giving first index four there as well. For $\ell\equiv3\bmod4$ take $r=1$, since $(q/\ell)=1$. For $\ell\equiv5\bmod8$ take $r^2=-1$, so $a=0$ and $(2/\ell)=(q/\ell)=-1$.

For the last case $\ell\equiv1\bmod8$ we want $a^2-1$ square and $a^2-2$ nonsquare. To see such an $a$ exists, write $\chi$ for the quadratic character. The two functions $\chi(a^2-1),\chi(a^2-2)$ each sum to $-1$ by counting $(a-y)(a+y)=1$ or $2$. The four inputs $a^2=1,2$ contribute zero in total to their difference. In the absence of the desired pair the functions must therefore agree everywhere else. Their difference weighted by $a^2$ would then sum to $-2+4=2$. But by Euler's criterion and summing powers over the field this sum modulo $\ell$ is
$$
 -(\ell-1)/2\equiv 1/2 .
$$
Indeed in $a^2((a^2-1)^{(\ell-1)/2}-(a^2-2)^{(\ell-1)/2})$ the coefficient of $a^{\ell-1}$ is $(\ell-1)/2$ and all other positive powers are lower. This contradiction gives the desired $a$. Solve $r^2-2ar+1=0$ and take $w^2=(2-a^2)/q$.


## 3. Meet the size and coprimality conditions

Use $v\equiv1,\ u\equiv r$ at the auxiliary primes of §2, together with the residues at $q$. Choose both primes in $(X,1.01X)$ for arbitrarily large $X$ by the prime number theorem in fixed arithmetic progressions (see Davenport, *Multiplicative Number Theory*, 3rd ed., the prime number theorem for arithmetic progressions). They are distinct by their residues at $q$. Now $A/z=(u/v+v/u)/2$ is close to one. To approximate $\theta_*$ use
$$
 \cos\theta=z/\sqrt Q,\qquad
 \frac{c}{z}\ \text{ close to }\ \sqrt{\frac{\sec^2\theta_*-(A/z)^2}{q}}.
$$
The target is positive. For fixed $B$ the permitted interval for $c$ has length at least a positive constant times $z$, by continuity uniformly for the indicated ratios $u/v$.

Require $c$ odd and $c\equiv zw$ at the odd primes in §2 other than $q$. This is one unit progression of fixed modulus $M$. To make $c$ coprime to $AD_0$, sieve out the primes of $AD_0$ not dividing $M$. If there are $k$ of them, the count remaining in an interval of length $I$ is at least
$$
 \frac{I}{M}\,2^{-k}-2^k
$$
by inclusion-exclusion. Here $k=o(\log z)$ by $k!\le |AD_0|=O(z^2)$. Removing the at most two forbidden classes for $Q\equiv0$ at each of $u,v$ costs only $O(\sqrt z)$ further choices, taking an interval of length proportional to $z$. Thus a suitable $c$ exists. The product $Q$ is odd. The ratio of the roots is non-torsion since otherwise $P^2/Q$ would be a rational algebraic integer, impossible for $Q>1$ coprime to $P$.

## 4. What the local fields see

For $j=q^{b-1}$ write $x=\alpha^{2j},y=\beta^{2j}$, so
$$
 C_b=\frac{x^q+y^q}{x+y}.
$$
This is a polynomial identity by the alternating geometric sum. The first index of $q$ is four, so $x+y\equiv0\bmod q$. The valuation $v_q(C_b)=1$ follows by binomial expansion, or by the [return valuation](return-rank.md#1-locate-the-old-factor). More precisely, as a polynomial in $x+y,xy$ the quotient is
$$
 q(-xy)^{(q-1)/2}+(x+y)^2\,G(x+y,xy)
$$
for integral $G$. The leading term at $x+y=0$ follows by putting $y=-x$ in the geometric sum, and all powers of $x+y$ are even. Since $xy=Q^{2j}$ and $(q-1)/2$ is odd, $N_b$ is a square unit modulo $q$. Also $C_b\equiv1\bmod8$ by [the even-trace calculation](divisor-angle.md#1-what-the-returning-prime-sees), so $N_b\equiv1\bmod8$.

At the odd nonsquare primes of $S$ the same formula with $x+y=0$ gives a square unit for $N_b$. Such primes do not divide the tested $U_{dq^i}, V_{dq^i}$ since $d$ is odd and the rank is four. They divide neither $V_{4r q^i}$ nor $U_{4r q^i}/U_{4q^i}$ for $r\mid 2R$, as the two fourth powers coincide at a unit and $\ell\nmid r$ (all prime factors of $2R$ are squares modulo $q$). At an odd prime of $PQ\Delta$, the cyclotomic value reduces to $P^{\varphi(n_b)}$ at a prime of $Q$, and to $Q^{\varphi(n_b)/2}$ at the other primes by the reduced root ratio $\pm1$. These are square units and $-q$ is a square there. This includes the remaining odd primes prescribed in $S$. All the local square assertions follow by lifting.

Finally at $L$ the ratio $\alpha/\beta$ has order six since $P^2=3Q$ and $L>3$. Thus $x/y$ has order three. Since $q\equiv-1\bmod3$, the quotient is $(xy)^{(q-1)/2}$ in the residue field, a nonzero square. Yet $(-q/L)=-1$. Therefore $N_b$ is a nonsquare there at every exponent. If no witness existed, the [initial return argument](divisor-angle.md#1-what-the-returning-prime-sees) would give $C_b=-qY^2$, which is impossible.

## Reproduction and limits

For a small auxiliary prime take $L=5$ and
$$
 u=1000007513,\quad v=1000216103,\quad c=36124110606616921 .
$$
This example needs no prescribed primes beyond two and $q$. The script [audit_finite_tests.py](audit_finite_tests.py) checks its angle through $B=3$ using rational bounds, the sign pattern, and the local choices in §2 for each odd prime below 10,000 other than $q$. It also tests that $5\mid V_3$ in the example. A single bad prime can be hidden when the character of a whole integer is taken.

This is a limitation of fixed finite tests across varying sequences. It leaves open a choice of test primes depending on the coefficients or index, a global argument, and Granville's fixed-sequence conjecture. There is no claim of a uniform bound on failures, novelty or Lean verification.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, checks and exposition.
