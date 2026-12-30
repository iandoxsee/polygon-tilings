# Removing exceptional primes in a narrower coefficient range

**Proof draft for review.** Take coprime nonzero integer coefficients $P,Q$ with $P^2<4Q$ and nontorsion root ratio. Assume an odd prime $q$ outside $Q(P^2-4Q)$ first divides the Lucas sequence at $H=2^c h$ with $h$ odd, $h\ge5$. Set $t=2^{\max(c-1,0)}$. Fix $C>0$, $0\le\alpha\le1/10$ and

$$ v>\alpha+(1+\alpha)/(4\sqrt e). $$

For all sufficiently large $q$, if $h\le Cq^\alpha$ and $t|P|/\sqrt Q\le q^{-v}$, then **every** $Hq^b$, $b\ge1$, has a prime outside the discriminant appearing for the first time to odd order. No signature assumption or exceptional set of primes is needed.

At fixed $H$ the exponent threshold drops from $1/4$ by direct Burgess on a progression to $1/(4\sqrt e)=0.15163\ldots$. At $\alpha=1/10$ it drops from $0.35$ to about $0.2668$. Since $q\le(2\sqrt Q)^{\varphi(H)}$ by the [height argument](multiplier-sieve.md#3-removing-the-angular-parameter), for fixed $H$ it suffices that

$$ |P|\le q^{1/\varphi(H)-1/(4\sqrt e)-\eta} $$

with any fixed $\eta>0$. This has positive exponent for small $\eta$ at $H=5,7,9,10,14,18$. The previous sieve allows larger coefficients at the cost of $X^{o(1)}$ possible exceptions in $[X,2X]$. Fixed $H$ in a fixed sequence has only finitely many possible $q$.

![Multiplying representatives into one progression forces a character on the small modulus.](smooth-twist.svg)

## 1. A short progression forces a twist

Decrease $v$ if necessary so $v<\alpha+(1+\alpha)/4$. Under failure the [two angular comparisons](multiplier-sieve.md#1-an-angular-comparison-for-all-powers-of-two) force the Legendre symbol $\chi(s)=(s/q)$ to be constant for $3\le s\le q^v$ in one class modulo $W=2h$. Use even $s\equiv1\bmod h$ for $c\ne1$ and odd $s\equiv2\bmod h$ for $c=1$. Indeed $q^v t\arcsin(|P|/(2\sqrt Q))/\pi<1/6$ for large $q$ by the stated bound and $1/(2\pi)<1/6$.

Put $Y=q^v/(2W)$. For any $m,m'\le Y$ positive, coprime to $W$ and congruent modulo $W$, multiply both by the same $W<d\le2W$ taking this class to the prescribed class. Cancelling $\chi(d)$ gives equality. Thus $\chi$ on these numbers depends only on the residue. Call this function on units $\psi$.

**Why it is a character.** Since $v>5\alpha/2$, $Y/W$ exceeds $\sqrt W$ by a fixed power of $q$. Units represented by positive integers through $Y/W$ generate the group. Otherwise a nonprincipal character modulo $W$ trivial on this subgroup has sum through $Y/W$ equal to the coprime count, $(Y/W)\varphi(W)/W+O(\tau(W))$, contradicting the Pólya–Vinogradov bound $O(\sqrt W\log(2W))$. Here $\tau$ counts divisors, and $\tau(W), W/\varphi(W)=q^{o(1)}$. Multiplying any such generator by any representative through $W$ stays below or at $Y$, so $\psi$ is multiplicative for these products and hence everywhere. Extend it by zero off the units.

## 2. A majority of smooth inputs

Take $X=q^{(1+\alpha)/4+\epsilon}$ with $\epsilon>0$ fixed sufficiently small that $\log X/\log Y$ stays strictly below $\sqrt e$ by a fixed margin. Write $A=\varphi(W)/W$. Among the $AX+O(\tau(W))$ coprime inputs, those divisible by a prime above $Y$ number at most

$$ \sum_{r\le X/Y,\ (r,W)=1}\pi(X/r)
 \le (1+o(1)) X\sum_{r\le X/Y,\ (r,W)=1}\frac1{r\log(X/r)} $$

by the prime number theorem. For $Y<X$ the last sum is $A\log(\log X/\log Y)+o(A)$. Indeed insert $\sum_{d\mid(r,W)}\mu(d)$ and compare the decreasing summand after $r=ds$ with its integral. This gives
$$
 \sum_{d\mid W}\frac{\mu(d)}d
 \max\left(0,\log\frac{\log(X/d)}{\log Y}\right)
 +O\left(\sum_{d\mid W}\frac1{d\log Y}\right).
$$
Removing $d$ inside the maximum costs at most $\log d/\log Y$ before the weight. The sum of $(1+\log d)/d$ over divisors is $O((1+\log\log(3W))^2)$ by the Euler product and Mertens estimates. For instance split primes at $\log(3W)$, using the product of the larger prime divisors at most $W$. The errors are $o(A)$ by the same product bound. For $Y\ge X$ the bad count is zero.

Thus strictly more than half the coprime inputs, by a fixed margin, have all prime factors at most $Y$. On each of them $\chi\psi=1$, giving a sum $\gg AX$.

## 3. Contradiction by Burgess

The primitive character inducing $\psi$ has conductor $f\mid\operatorname{rad}(h)$ since its values on units are signs, $h$ is odd, and the kernel of reduction at an odd prime power has odd order. The primitive product with $\chi$ has squarefree conductor $fq$ and is nonprincipal. Remove the extra coprimality constraints by inclusion-exclusion over $d\mid W$ coprime to $f$. Terms with $d>q^{\epsilon/2}$ contribute in total at most $\tau(W)Xq^{-\epsilon/2}$. On each other term we have length $X/d\ge q^{(1+\alpha)/4+\epsilon/2}$. The Burgess bound for cube-free modulus $N=fq$ at length $L$ is

$$ \ll_{r,\eta} L^{1-1/r}N^{(r+1)/(4r^2)+\eta}. $$

Taking $r$ sufficiently large and then $\eta>0$ sufficiently small saves a fixed power of $q$ since $N\ll q^{1+\alpha}$. Summing gives $o(AX)$, impossible.

This uses the classical smooth-number argument for least nonresidues and D. A. Burgess, *On character sums and L-series. II*, Proc. London Math. Soc. (3) 13 (1963), 524–536. No priority claim is made. [Finite audit](audit_period_switch.py) checks the progression transfer. The analysis is a paper proof. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and verification.
