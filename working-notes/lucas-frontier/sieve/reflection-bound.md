# Two bounds on an inverse-slope symmetry

**Proof draft for review.** This note addresses one step of the complex-root Lucas problem. There is a uniform obstruction to the symmetry forced by the inverse slopes. A prime occurring once is controlled by a Kloosterman sum. The product of the repeated primes is then controlled by a polynomial degree. Neither argument involves the exponents themselves.

Write $m=HS$ for an odd squarefree integer with at least two prime factors. Let $s$ be a positive integer with $H=\gcd(m,s)$ and $S>1$. Put $k=\omega(m)$. All counts below are modulo two. Define
$$
 F(t)=\#\{1\le j\le 2t:(j,m)=1\},\qquad
 G(t)=\#\{1\le j\le 2t:(j,2m)=1\}.
$$
Both functions are periodic modulo $m$. Put $g(t)=t/(1+st)$ modulo $m$, defined whenever $1+st$ is a unit. Consider the two alternatives
$$
 F(t)+F(g(t))=[(t,m)=1]\quad\text{for all such }t, \tag{E}
$$
$$
 G(t)=G(g(t))\quad\text{for all such }t. \tag{M}
$$
In particular we include **nonunits** in the domain.

**Claim.** If either alternative holds, then
$$
 \varphi(H)\le S,\qquad
 \sqrt q \le 256\cdot 3^k(3+2\log q)^{2^{k+1}}
 \quad\text{for every prime }q\mid S. \tag{1}
$$
Moreover **no prime $q\ge7$ in $S$ can exceed $S/q$**. In particular, for each fixed $k$ only finitely many radicals $m$ can pass either test. The bound is effective but very large. More generally for any fixed $\eta>0$ both tests fail for all sufficiently large $m$ with $k\le(1-\eta)\log_2\log m$. Here $\log$ is natural. These conclusions are independent of the relative sizes of the primes.

![Two changes in a short interval distinguish fibers.](reflection-bound.svg)

## 1. What this proves for Lucas sequences

Take coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ and $P^2<4Q$. We use the [arithmetic comparison](compression.md) for the recurrence $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. Assume the homogeneous cyclotomic factor at the index is a signed square. Here are the exact implications.

* At $n=ms$ or $2ms$, $s>1$ odd with all its primes in $m$, assume the sign cutoff is $0,-1$ or $(m-1)/2$ modulo $m$. At an end the [inverse comparison](reflected-grids.md#1-reflect-also-at-nonunit-parameters) gives (E), at a midpoint (M). Indeed $F(t)=\sum_{d\mid m}[2(t\bmod d)>d]$ by inclusion-exclusion and $G(t)=F(t)+F(t/2)$ with modular division by two. The latter subtracts even positions, since a complete period of units has even size.
* At $n=2ms$ with $s\ge4$ even, all odd primes of $s$ in $m$, assume the cutoff can be placed at a multiple of $2m$ without crossing a unit. Then (M) holds by the argument below.

In both cases $S$ consists of the odd primes occurring exactly once. Thus (1) applies to these configurations. A proof that the lower sign equations always force the indicated cutoffs would remove the cutoff hypothesis. A returning prime times a signed square is a separate problem. This is not a witness theorem for unrestricted indices.

**Even comparison including nonunits.** Follow [the even proof, §§2–3](mixed-reflection.md). Use an odd lift $t$ of any admissible class and $t'=-t/(1+st)$ modulo $2m$, also lifted odd and positive. The slopes $1+st$ and $1+st'$ are units inverse modulo $n$ even when $t$ is a nonunit. In the reference evaluated at the latter inverse the bit is
$$
 \sum_{v\mid m}\lfloor t'/v+1/2\rfloor=G(t').
$$
Indeed the offset $1/(2vs)$ cannot reach a quarter boundary from the grid of denominator $2v$. The floor counts odd multiples of $v$ through $2t'$. Reversing the roles gives $G(t)$. Also $G$ is even by reflection, so $G(t')=G(g(t))$.

For the real counts, the base floors $\lfloor tj/(2m)\rfloor$ have the same total parity on complete blocks of unit positions as those for $t'$. Their difference is periodic. Over the first block, $tj$ and $t'j$ have the same multiset of least residues since $t'$ is a unit multiple of $t$. The difference of numerator sums on the first block is $(t-t')m\varphi(2m)$ by pairing $j,2m-j$. This is divisible by $4m$ because $t-t'$ and $\varphi(2m)$ are both even, so division by $2m$ leaves an even difference. At height $i\ge1$ the crossing positions satisfy
$$
 is\le j\le K,\qquad tj\equiv-i\bmod 2m
$$
where $K$ is the cutoff. Reflection $j\mapsto is+K-j$ exchanges the congruences by $t+t'+stt'=0$ modulo $2m$. This preserves units. At primes dividing $t$, $i$ vanishes and the image is $-j$ modulo that prime. At the other primes both multipliers are units and the congruences prove the assertion. Equality of the real counts now gives (M).

## 2. The repeated primes

There is nothing to prove when $H=1$. Take $a$ modulo $S$ with $a,1+sa$ both units. Such a choice exists by avoiding two residues at each odd prime. Write $b=g(a)$ modulo $S$. Then $a\ne b$ even modulo each prime of $S$. As $t$ runs over $a$ modulo $S$, $z=2t\bmod H$ runs over every class and $2g(t)\equiv z\bmod H$.

Compare the equation at $t$ and $t+C$ where $C=S/2$ modulo $m$ in (E) and $C=S$ in (M). Their images under $g$ differ by $C$ modulo $m$, by reduction at $S$ and $H$. Put $u_D(j)=[(j,D)=1]$ and
$$
 c_i=u_S(2a+i)+u_S(2b+i).
$$
In (M) the resulting identity is
$$
 \sum_{\substack{1\le i\le2S\\i\ {\rm odd}}} c_i u_H(z+i)=0.
$$
For (E) sum over all $1\le i\le S$ and add $u_H(z)+u_H(z+S)$ on the left. This pair is the change of the right side. Here $2t$ advances by $S$ modulo $m$, and complete periods of units have even length in the list of allowed positions.

Replace $u_H(z+i)$ by $X^i$ to obtain a polynomial over $\mathbb F_2$. In (E) it has degree at most $S$ and constant coefficient one. In (M) the odd positions run through all residues modulo $S$ and the two translates of $u_S$ differ. Indeed prescribe $2a+i=0$ at one prime and $2b+i\ne0$ at the others. Thus in (M) the polynomial has the form $X D(X^2)$ with $D$ nonzero of degree less than $S$.

The polynomial vanishes at every primitive $H$th root $\xi$ in $\overline{\mathbb F}_2$. Multiply the identity by $\xi^{-z}$ and sum over $z$. The common factor $\sum_z u_H(z)\xi^{-z}$ is one by inclusion-exclusion, since the sum on multiples of each proper divisor vanishes. In (M) squaring permutes the primitive roots, so $D$ vanishes on them too. Counting roots proves $\varphi(H)\le S$.

## 3. When a singleton dominates the other singletons

Suppose $S=qB$, with $q$ prime, $q>B$ and $q\ge7$. We show directly that both symmetries are impossible. This complements the [single-coordinate test](singleton-note.md) by leaving the repeated primes free.

Restrict to $t\equiv0\bmod B$. Write $z=2t\bmod H$, $x=2t\bmod q$. The map $g$ fixes $z$ and acts by translation by $s/2$ on $1/x$ at nonzero $x$, except at the pole. This is a cycle with zero removed, hence a connected path. When $B>1$ the right side of (E) is always zero on these positions. Thus in either comparison the count at each fixed $z$ is constant for all $x\ne0$.

Advance $2t$ by $D=B$ in (E) or $D=2B$ in (M). For fixed $z$ the change of count must be constant for $x\ne0,-D$. Ignoring the filter at $q$ gives a fixed baseline. The correction to that baseline counts the positions $1\le i\le D$ satisfying
$$
 (i,B)=1,\qquad (z+i,H)=1,\qquad x=-i\bmod q ,
$$
restricting also to odd $i$ in (M). There are at most $\varphi(B)<q-2$ candidate positions, distinct modulo $q$ (in (M) even differences of magnitude less than $2q$). Some candidate avoids both exceptional residues. For $\varphi(B)>2$ use the count before the $H$ filter and then choose $z=1-i\bmod H$ to keep a chosen candidate. For $B=3$ take $i=1$ and $z=0$, since $q\ge7$. The correction therefore takes both values for one fixed $z$, a contradiction.

If $B=1$, then $H>1$. In (M) the same proof works with the single candidate $i=1$ and $D=2$. In (E) the fiber $z=0$ is constant for $x\ne0$, while the fiber $z=1$ alternates along the path because now $t$ is a unit. Advancing $2t$ by one from $z=0$ to $z=1$ adds one allowed position whenever $x\ne-1$. Thus the latter fiber has one value on at least $q-2$ nonzero positions. Alternation permits only $(q-1)/2$. This is impossible.

## 4. An almost constant function on each fiber

Fix $q\mid S$ prime and set $h=m/q$. Hold $t\bmod h$ fixed at an admissible residue $r$, meaning $(1+sr,h)=1$. Write $x=t\bmod q$ and let $f_r(x)$ be $(-1)^{F(t)}$ or $(-1)^{G(t)}$, according to the equation used. If $r'=g(r)\bmod h$, then
$$
 f_r(x)f_{r'}(x/(1+sx))=\text{a fixed sign}
 \qquad(x\ne0,-1/s).
$$
This follows because $(t,m)=1$ depends only on $r$ once $x\ne0$. The exceptional pole exists since $q\nmid s$.

For the Fourier expansion on $\mathbb F_q$ use normalized coefficients so the constant coefficient is the mean. The sum of their absolute values is at most
$$
 L=(3+2\log q)^{2^k}.
$$
Indeed the divisor formula in §1 gives at most $2^k$ sign factors depending on $x$, even for $G$, because only divisors divisible by $q$ vary. For a divisor $qd$ write the least representative as $r_d+d j$ where $r_d$ is fixed modulo $d$ and $0\le j<q$ is affine in $x$ with nonzero slope. The same applies to $t/2$. Each sign is thus an interval sign after an affine permutation. At frequency of least nonzero magnitude $v$, an ordinary interval sign has coefficient bounded by $1/v$ by geometric summation and $\sin(\pi v/q)\ge2v/q$. Summing and using convolution proves the bound.

Let $\mu_r$ be the mean. The normalized correlation over all $x\ne-1/s$ (divide by $q$) has magnitude at least $1-3/q$. Its constant-frequency pair contributes $(1-1/q)\mu_r\mu_{r'}$. Each other frequency pair contributes, before multiplying by the coefficients, at most $2/\sqrt q$ in magnitude. In fact substituting $y=1+sx$ leaves a constant phase times
$$
 q^{-1}\sum_{y\ne0}\exp(2\pi i (Ay+B/y)/q)
$$
for $A,B$ not both zero. If one vanishes use geometric summation. Otherwise this is the classical Kloosterman bound of A. Weil, [*On some exponential sums*, Proc. Natl. Acad. Sci. USA 34 (1948), 204–207](https://doi.org/10.1073/pnas.34.5.204).

It follows that $|\mu_r|\ge1-3/q-2L^2/\sqrt q$. Thus in each admissible fiber the sign disagrees with some constant on at most a fraction
$$
 \delta=3/(2q)+L^2/\sqrt q
$$
of the positions.

## 5. An interval where the sign has to change

Suppose the second inequality of (1) fails, so $\sqrt q>256\cdot 3^k L^2$. Put $c=\lfloor q/8\rfloor$, which is at least $q/16$ and exceeds $2\cdot9^k$. Choose $r$ modulo $h$ so that $r$ and $r+c$ are both admissible. Compare the signs at $t$ and $t+c$ as $t$ ranges over the fiber of $r$. Their product is constant except on at most $2\delta q$ positions.

On the other hand this product gives the parity of the allowed entries in $(2t,2t+2c]$. The filter away from $q$ is fixed on our fiber. A change from that fixed parity occurs precisely when the interval contains a multiple of $q$ that passes the other filters. There can be only one such multiple because $2c<q$. There are at most $2c$ possible residues for $t\bmod q$ where this happens.

For a lower bound take each of the $c$ integers $t_0$ with $2t_0<q\le2t_0+2c$. Average over all admissible pairs $r,r+c$ modulo $h$, choosing $r$ uniformly. In the fiber of $r$ at the position $t\equiv t_0\bmod q$ the unique multiple of $q$ is $2t+q-2t_0$. It is odd, so both versions of the count apply.

At each prime $\ell\mid h$, admissibility of the pair removes at most two values of $r$. For $\ell\ge5$ at least three remain, and at most one makes the candidate divisible by $\ell$. If $3\mid h$, fix any admissible $r\bmod3$ in the averaging. Discard the $t_0$ for which the candidate is divisible by three. At least $c/2$ values of $t_0$ remain since only one class is lost and $c\ge6$. The other primes are independent by the Chinese remainder theorem. Thus some admissible pair has at least
$$
 (c/2)(2/3)^k\ge q/(32\cdot3^k)
$$
changes from the fixed parity. This exceeds $2\delta q$ by assumption. At least $q-2c$ positions keep the fixed parity, also more than $2\delta q$. Neither constant can work. This proves (1).

## 6. Removing the relative size assumptions

Since $\varphi(H)\ge\sqrt H$ for odd squarefree $H$, we have $m\le S^3$. Hence the largest prime $q\mid S$ satisfies $\log q\ge(\log m)/(3k)$. The second inequality of (1) requires
$$
 \tfrac12\log q\le\log256+k\log3+2^{k+1}\log(3+2\log q).
$$
If $k\le(1-\eta)\log_2\log m$, the right side is $O((\log m)^{1-\eta}\log\log m+\log\log m)$, smaller than the lower bound on the left for sufficiently large $m$. This proves the stated range.

The [finite checks](audit_reflection_bound.py) illustrate the two calculations without being used to infer the theorem. The argument depends on the linked sign comparisons and the classical exponential sum estimate. It has no end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks. No priority claim is made.
