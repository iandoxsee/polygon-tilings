# Removing the prime bound in three families

This note concerns the test in [Checking many composite indices at one prime](largest.md). It proves three sufficient conditions for that test to work with no size bound on the prime. The conclusions about Fibonacci or other Lucas sequences still require the [reciprocity argument](../reciprocity/signs.md).

## Statement

Let $q\ge7$ be prime, $q\equiv3\bmod4$ and $d=(q-1)/2$. Put $h=2^{\omega(d)}$, where $\omega$ counts distinct prime factors. Then $AJ_q\ne0$ in any of the following situations.

1. $d=\ell^e$ is a prime power and the order of $2$ modulo $d$ is $\ell^{e-1}$ times its order modulo $\ell$.
2. Some power of $2$ is $-1$ modulo $d$, and either $h\le8$ or $q>h!$.
3. For some divisor $m>1$ of $d$, every unit modulo $d$ congruent to $1$ modulo $m$ is a power of $2$ modulo $d$. Put $s=m\cdot 2^{\#\{p:p\mid d,\,p\nmid m,\,p\text{ prime}\}}$. Require $q>s!$.

The first case includes all safe primes $q\ge7$. For example $q=251$ has $d=125$ and the order grows from $4$ to $100$. The third handles $q=241498268327$ with $d=7\cdot29^7$ and $m=7$. Indeed the order of $2$ modulo $7$ is $3$ and modulo $d$ it is $3\cdot28\cdot29^6$, so the powers of $2$ reducing to one modulo $7$ have the required cardinality. Inversion is impossible modulo $7$ in this example.

Each qualifying largest prime allows **every** subset of the smaller primes above three, arbitrary positive exponents on the primes chosen including $q$, arbitrary powers of two and up to one factor of three. These statements impose no numerical search bound. They do not assert infinitude of primes in any of these families.

## A correlation identity

Write $G=\mathbb F_q^\times/\{\pm1\}$, cyclic of odd order $d$. For $x\in\mathbb F_q^\times$, use the representative $1\le x<q$ in $f(x)=[x>q/2]$. Let $\epsilon(x)$ be the Legendre bit and put $g(x)=f(x)+\epsilon(x)$ in $\mathbb F_2$. As $\epsilon(-1)=1$, $g$ is well defined on $G$. Write
$$
 C(u)=\sum_{x\in G}g(x)g(ux),\qquad T_tF(x)=F(tx),\qquad \Delta_t=1+T_t.
$$
Then, up to an additive constant independent of $u$,
$$
 J_q(u)=(\Delta_{1/3}\Delta_2 C)(u/2).
$$
Indeed $f(x/2)$ records the parity of $x$ in $[1,q-1]$. For $1\le j\le d$, the indicator of $q/6<j<q/2$ is
$$
 f(3j)+f(j)+f(3j/2)+f(j/2)=(\Delta_3\Delta_{1/2}g)(j).
$$
The last two terms on the left sum to $\lfloor3j/q\rfloor$ modulo two. For $u$ odd, the floor $\lfloor ju/q\rfloor$ has parity $f(ju/2)+f(j/2)$. Replacing $f$ by $g$ here adds $\epsilon(u)$, which cancels since the interval has even length. Moving the two differences to the other argument of the sum gives the identity.

All characters of $G$ may be taken over $\overline{\mathbb F}_2$ since $d$ is odd. Call a character faithful if it has order $d$. For each prime $p\mid d$, take $t_p$ of order $p$. The operator $A=\prod_{p\mid d}\Delta_{t_p}$ keeps precisely the faithful characters, multiplying each by a nonzero scalar. Both $2$ and $3$ are nonidentity in $G$. Thus $AJ_q\ne0$ is equivalent to some faithful $\chi$ with
$$
 \widehat g(\chi)\widehat g(\chi^{-1})\ne0,\qquad
 \widehat g(\chi)=\sum_{x\in G}g(x)\chi(x).
$$
This follows by multiplying out the transform of $C$.

## Prime power case

Let $d=\ell^e$ as in case 1 and identify $G$ with the nonzero squares in $\mathbb F_q$ by taking the unique square in each sign pair. Let $H\subset G$ have order $\ell$. Assume that the displayed product vanishes for every faithful character. Since $g$ is binary, nonvanishing of its transform is preserved by squaring characters. By the order hypothesis, the powers of $2$ modulo $d$ contain every unit congruent to $1$ modulo $\ell$. Thus for every nontrivial character $\theta$ of $H$, either all extensions of $\theta$ to $G$ have vanishing transform or all extensions of $\theta^{-1}$ do. Indeed every extension is faithful and the extensions with given restriction are permuted transitively by these powers.

It follows that the functions $t\mapsto g(tx)$ on $H$, for all $x\ne0$, have no inverse pair of nontrivial characters between their supports. By character orthogonality, for every $x,y\ne0$,
$$
 \sum_{t\in H}f(tx)f(ty)=
 \left(\sum_{t\in H}f(tx)\right)
 \left(\sum_{t\in H}f(ty)\right).                     \tag{1}
$$
Here $f$ differs from $g$ only by a constant on each coset, and the odd integer $|H|$ equals one in the coefficient field.

Replace $f(x)$ by $b(x)=f(x/2)$ and set $b(0)=0$. The same identity holds for all $x,y\in\mathbb F_q$. Take the additive Fourier transform in both variables using a primitive $q$-th root $\zeta\in\overline{\mathbb F}_2$. For nonzero $x$,
$$
 \widehat b(x)=\sum_{j=1,3,\ldots,q-2}\zeta^{jx}=\frac1{1+\zeta^x}=:r(x).
$$
Multipliers $t$ become $t^{-1}$, which just permutes $H$. Therefore (1) holds with $r$ in place of $f$ for nonzero arguments.

Set $\psi(x)=\sum_{t\in H}r(tx)$. The identity
$$
 r(x)r(y)=r(x+y)(r(x)+r(y)+1)
$$
holds whenever $x,y,x+y$ are nonzero. Sum over simultaneous multiplication of $x,y$ by $t\in H$ and apply (1) to each of the three products. This gives
$$
 \psi(x)\psi(y)=\psi(x+y)(\psi(x)+\psi(y)+1).
$$
Also $\psi(-x)=1+\psi(x)$. If $\psi(1)$ were zero or one, induction by adding one would give that same value at all nonzero arguments, contradicting the sign identity. The same applies with any nonzero starting point. Thus
$$
 L(x)=1+1/\psi(x)
$$
is defined, nonzero and different from one for $x\ne0$. The last functional equation implies $L(x+y)=L(x)L(y)$ for nonzero $x,y,x+y$. The sign identity gives $L(-x)=1/L(x)$. Setting $L(0)=1$ makes this a nontrivial additive character. Since $q$ is prime it is injective, contradicting invariance under $H$.

## A bound on the length of a dependence

Let $S$ consist of $u$ nonzero squares in $\mathbb F_q$, with nonzero coefficients $a_s\in\overline{\mathbb F}_2$. We claim that
$$
 \sum_{s\in S}a_s g(sx)=0\quad(x\in G)
$$
forces $q\le u!$ provided $\sum a_s=0$. Indeed the same relation then holds with $g$ replaced by $b$, for all $x\in\mathbb F_q$, since $\epsilon(sx/2)$ is independent of $s$ at $x\ne0$. Additive Fourier transformation gives
$$
 \sum_{s\in S}a_s r(x/s)=0\quad(x\ne0).
$$

Suppose $q>u!$. Consider the lattice of vectors in $\mathbb Z^u$ whose reductions modulo $q$ are scalar multiples of $(1/s)_{s\in S}$. Its index is $q^{u-1}$. The open region $\sum|z_s|<q/2$ in $\mathbb R^u$ has volume $q^u/u!$, by splitting into the $2^u$ orthants and using the simplex volume. Since this exceeds the volume of a fundamental domain, some two points of the region differ by a nonzero lattice vector, by translating all its pieces into that domain. The resulting vector $v$ has $\sum|v_s|<q$, so its reduction corresponds to a nonzero multiplier. Its coordinates have distinct absolute values since $-1$ is a nonsquare.

Apply this multiplier in the Fourier relation. Changing negative exponents to positive ones adds a constant $c$ because $r(-x)=1+r(x)$. Write $w_s=|v_s|$ and clear denominators, obtaining
$$
 \sum_{s\in S}a_s\prod_{t\in S\setminus\{s\}}(1+X^{w_t})
   = c\prod_{t\in S}(1+X^{w_t})
$$
at every nonidentity $q$-th root. As $u\ge2$ this holds at one too. Its degree is less than $q$, so it holds as a polynomial identity. The constant terms force $c=0$. At the smallest exponent $w_s$, the coefficient on the left is $\sum_{t\ne s}a_t=a_s\ne0$. This is a contradiction.

## When a power of two acts by inversion

In case 2 the squaring property makes it enough to prove $Ag\ne0$. If $Ag=0$ we have exactly the dependence just excluded, with all coefficients one and $S$ the $h$ subset products of the $t_p$, lifted to nonzero squares. Their sign classes are distinct since their component orders are different primes. This proves the result for $q>h!$.

For $h=2$ this suffices. For $h=4$ the set of reciprocal multipliers takes the form $1,a,b,ab$. Clear denominators directly in the Fourier relation before changing any signs. The numerator in $\mathbb F_2[X]/(X^q-1)$ must vanish since it is zero at all $q$ distinct roots including one. It lists each odd subset sum once modulo two, since the multiplicity of a subset of size $k$ is $4-k$. Each singleton must match a triple, so the set is invariant under $x\mapsto1+a+b+ab-x$. This involution has at most one fixed point and the cardinality is even. Therefore there are two disjoint pairs with equal sums. The three pairings force one of $(1-a)(1+b),(1+a)(1-b),(1-a)(1-b)$ to vanish, impossible.

For $h=8$ the [short check](faithful.py) with [saved output](faithful.txt) handles the remaining $q\le8!=40320$ by direct evaluation of $AJ_q$. Of the 702 primes in that range with $q\equiv3\bmod4$ and $\omega(d)=3$, precisely 31 have the inversion property. All 31 pass.

## Restricting characters

In case 3 take $H$ of order $m$ and any faithful character $\theta$ of $H$. There exists a faithful character of $G$ extending it, since reduction of units from $d$ to $m$ is surjective. Consider the operator
$$
 B_\theta=\left(\sum_{t\in H}\theta(t)T_t\right)\prod_{p\mid d,\ p\nmid m}\Delta_{t_p}
$$
where the product is over primes. Under our transform convention it keeps precisely the faithful characters restricting to $\theta$. Its expansion uses $s$ distinct translations with nonzero coefficients summing to zero. Indeed the subgroups used have pairwise coprime orders and the sum of $\theta$ is zero. The length bound now implies $B_\theta g\ne0$. By hypothesis, the faithful extensions of $\theta$ are permuted transitively by powers of two. Thus the transform of $g$ is nonzero at **every** faithful character restricting to $\theta$. Applying the same argument to $\theta^{-1}$ gives the required inverse pair.

The cases do not cover all primes. In particular the argument leaves open how to control simultaneous inverse pairs when squaring has many small orbits. The project used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments, computations and writing. This is a working proof for independent review.
