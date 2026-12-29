# Removing the two-prefix question at repeated primes

**Proposed theorem for review.** For coprime nonzero integers $P,Q$ with $Q\equiv2\pmod4$ and $P^2<4Q$, put $U_0=0$, $U_1=1$ and $U_{n+2}=PU_{n+1}-QU_n$. A witness is a prime outside the discriminant that first divides the sequence at the given positive index and does so to odd order.

Here are two consequences. In both, take $N$ odd or divisible by four. The conclusion is a witness at $N$ and, for odd $N$, also at $2N$.

* Suppose **every prime of $N$ occurs at least twice**, with at least two distinct primes. Write $S$ for the product of the distinct odd primes. If $S\ge5$ and $S\le20000$ for odd $N$ or $4S\le20000$ for even $N$, the conclusion holds. The exponents have no upper bound.
* The conclusion also holds at $N=3\cdot13\cdot5^a7^b11^c$ for **all** $a,b,c\ge2$.

The bounds come solely from checking the [homogeneous question H](descent.md#1-two-elementary-questions). A proof of H at the corresponding levels would remove them. The argument never uses the two-prefix question D.

**Why two slopes?** A missing witness forces a cutoff in an ordered list. H at a smaller level puts that cutoff at a block boundary or halfway through a block. At a boundary, each complete block treats multipliers with the same gcd alike. At a midpoint, one slope leaves part of a block. Doubling the slope and adding the equations cancels all even crossings. The remaining crossings start at midpoints too. Now we can detect a disagreement by evaluating a polynomial at one root of unity.

![Even heights cancel and each remaining interval has a whole number of blocks](spectrum.svg)

The [four-slope argument](crossings.md) removes the endpoint assumption and both size bounds when the old-prime contribution is absent and at least two odd primes occur. The argument below also works in some cases with an old prime.

## 1. General statement

Assume $N$ has mixed support (at least two distinct prime divisors). Choose **any odd** $s\ge5$ with $s^2\mid N$. Put

$$
 B=\operatorname{lcm}(s,\operatorname{rad}N),\qquad
 A=\begin{cases}B&N\text{ odd},\\2B&4\mid N.\end{cases}
$$

Assume the conclusion of H at $A$, allowing small levels as well. This is automatic by [the computation](endpoints.txt) when $A\le20000$.

Let $q$ be the largest prime of $N$, and $h=N/q^{v_q(N)}$. Use $M=N/q$ if $q\nmid s$ and $h$ divides at least one of $q-1,q+1$. Otherwise take $M=N$. Write $T$ for the product of the **odd** primes of $M$ absent from $s$. In an algebraic closure of $\mathbb F_2$, define

$$
 P_0(z)=\frac1{1+z},\qquad W(z)=P_0(z)+P_0(z^2)=\frac{z}{(1+z)^2}.
$$

**Criterion.** The conclusion holds if $T=1$, or if for some primitive $s$th root $z$,

$$
 \sum_{w\mid T} W(z^w)\ne0. \tag{1}
$$

For $T=1$ this sum is automatically nonzero. The first consequence follows on taking $s=S$. Two useful ways to check (1) are as follows.

* For $T$ a prime, (1) holds exactly when $T\not\equiv\pm1\pmod s$. Cross multiplication gives $W(x)=W(y)$ precisely when $(x-y)(1-xy)=0$. The excluded residues describe a failure of this test alone.
* For any $T>1$, it suffices that $2\sum_{w\mid T}w\le\varphi(s)$. Multiply the sum in (1) by $\prod_{w\mid T}(1+z^w)^2$. The numerator has degree strictly below the bound on the left. It is nonzero since the coefficient of $z$ is one. All $\varphi(s)$ primitive roots are distinct, and none kills a denominator. For the second consequence, $s=385$, $T=39$, $A=15015$ and $112<240$.

The criterion depends on a square divisor and the primes present. Even when (1) vanishes for every primitive root, it may be possible to change $s$. No choice exists at a squarefree $N$.

## 2. Where H enters

Assume there is no witness. Use [the sign comparison](descent.md#2-what-removing-a-prime-does) and write $k<N/2$ for its nonnegative integer cutoff. Since $A$ has the same primes as $N$ and is a proper divisor, its lower equation is

$$
 F_A(k\bmod A,r)=L_A(r)
$$

for every odd unit at $A$, with the allowance of H. Indeed $A\mid N$ and any odd prime dividing $s$ has strictly smaller valuation at $A$. First take the reference trace down one repeated step at such a prime. It is zero, so it stays zero at $A$. The relative norm of the reference is therefore 1 modulo four. The coprimality filter is unchanged. Complete periods of the lower real sign vanish by reflection. If an old prime is possible, its order condition descends because the part of $A$ away from $q$ divides $h$. Its contribution depends only on the test modulo twice that smaller part. This is the same argument as for one step in the linked comparison.

Fold about $A/2$ and apply H. For odd $A$ the possibilities for $k\bmod A$ are $0,A-1,(A-1)/2$. For $4\mid A$ they are $0,A-1,A/2-1,A/2$ since $A/2-1$ is a unit. Thus we can use

$$
 k\equiv0\pmod B\quad\text{or, only for odd }N,\quad k\equiv (B-1)/2\pmod B. \tag{2}
$$

We increased a cutoff one short of a block boundary by one. Such a boundary contributes nothing even with the filter at $M$, since every prime of $s$ divides it. Equivalently use the original sums with the lower sine denominator before folding.

For $M=N$ the necessary sign equation is
$F(N,M,k;r)=J(N,M;r)+L(r)$
in [the notation of the certificate theorem](compression.md#1-the-sign-equations). Here $L=0$ unless $q\mid s$ and an old prime is possible, in which case it depends only on $r\bmod 2h$. For $M=N/q$ the [paired comparison](compression.md#why-the-paired-equation-holds) adds $F(M,M,k\bmod M;r)$ to the left side and removes $L$. We use only the arithmetic inputs of those earlier drafts.

## 3. Complete blocks at both cutoffs

Let $D=N/s$ and take $u=0,\ldots,s-1$, **including nonunits**. Use

$$
 r=1+2uD.
$$

Every prime of $N$ divides $D$. At a midpoint add the equation at $r'=2r+N$, another odd unit. Subtract the value at $u=0$ throughout. This ignores constants.

We show that the resulting real bit depends only on $\gcd(u,s)$, and is zero when $T>1$. Consider each real sum separately. Its denominator $V$ is $N$ or $M$, its cutoff $K$ is $k$ or $k\bmod M$, and its filter is coprimality to $M$. Write $D_V=V/s$, $a=N/V$ and $b=\operatorname{lcm}(s,\operatorname{rad}M)$. Then $b\mid D_V$, $a$ is a unit modulo $s$ and $r=1+2auD_V$. The block length $b$ divides $B$. At an odd midpoint the quotient $B/b$ is odd. Thus the same boundary or midpoint rule holds for $K$ with block length $b$.

Expand the first floor as

$$
 \left\lfloor\frac{2au j}{s}+\frac jV\right\rfloor
 =\left\lfloor\frac{2au j}{s}\right\rfloor+
 \sum_{1\le i\le j/D_V}[2au j\equiv-i\pmod s].
$$

At a boundary, for fixed $i$, count positions from $iD_V$ through $K$. Both endpoints are block boundaries, which are nonunits. At a midpoint expand the first floor the same way and add the second floor. The extra integer $aj$ in it is constant in $u$. Even heights $2i$ in the second expansion cancel exactly with heights $i$ in the first since 2 is invertible modulo $s$. The remaining counts have

$$
 i\text{ odd},\qquad iD_V/2\le j\le K,\qquad 4au j\equiv-i\pmod s.
$$

Here $D_V/b$ is odd, so rounding the lower endpoint down gives the same residue modulo $b$ as $K$. The interval again contains an integer number of complete blocks. For instance, in the diagram $V=225$, $s=b=15$ and $K=37$. The remaining intervals $8,\ldots,37$ and $23,\ldots,37$ have lengths 30 and 15. In either case each complete block has the same count for multipliers of equal gcd with $s$ by permutation of the units. Every unit class modulo $s$ occurs $\varphi(T)$ times in a block by CRT, including for even $b$ since the extra factor 2 has just one unit. Hence all these counts are even if $T>1$.

For the base floors $\lfloor 2au j/s\rfloor$, or their sum with $\lfloor 4au j/s\rfloor$, the same complete-block assertion follows by taking the parity of the least residues, since $s$ is odd and the numerators are even. At a midpoint we also need the paired base floors over the first half block. Put $g=(u,s)$ and $v=s/g$. For $v=1$ they give zero. Otherwise their parity at $j$ is

$$
 \left\lfloor\frac{(2+v)xj}{v}\right\rfloor+
 \left\lfloor\frac{xj}{v}\right\rfloor,\qquad x=2au/g.
$$

Indeed $x$ is even. This is periodic modulo $v$ and unchanged by negation of $xj$. Each opposite pair modulo $v$ is represented $\varphi(b)/\varphi(v)$ times on the half list at $b$. Multiplication by $x$ just permutes those pairs. The multiplicity is even for $T>1$. This proves the assertion without a condition on how many prime factors $s$ has.

## 4. The reference at one frequency

For a bit vector $f$ evaluate $\widehat f(X)=\sum_{u=0}^{s-1} f(u)X^u$ at a primitive $s$th root $X$ in characteristic two. A function of the gcd gives a value fixed by squaring, because doubling permutes the residues and preserves gcd. That value lies in $\mathbb F_2$. Every function of a proper divisor period gives zero by a geometric sum. In particular any remaining $L$ disappears since $q\mid s$ and changing $u$ by $s/q$ changes $r$ by $2N/q$ and $r'$ by $4N/q$.

Write $H(y)=[2(y\bmod s)>s]$. For $w\mid\operatorname{rad} M$ put $v=N/w$. The first inverse bit is

$$
 [2(r^{-1}\bmod v)>v]=[s\nmid wu]+H(2wu).
$$

Indeed $N\mid D^2$ gives the inverse $1-2uD$. In fractions of $v$ the offset $1/v$ cannot push a nonzero residue across the midpoint or through 1. With $e=(s,w)$ the step is $e/s$ and $v\ge s^2/e$ since $w$ is squarefree. This also gives $v>2$, excluding the extra correction at 2.

At an odd midpoint the second bit is

$$
 [2((r')^{-1}\bmod v)>v]=[s\mid wu]+H(wu).
$$

In fact twice the second inverse reduces to $1+(-2uw\bmod s)D/w$ in the least residue range. Its parity detects the upper half since $v$ is odd and $D/w$ is odd. Thus in the sum of the two bits the bracket terms contribute only a constant. At even $N$, pairing $w$ odd with $2w$ instead cancels the two identical nonzero indicators, leaving $H(2wu)+H(4wu)$.

Only $w$ coprime to $s$ survive evaluation, because other terms have a proper divisor period. For unit $w$, the transform of $[s\nmid wu]$ is 1. Its total in the single odd boundary case is one for $T=1$ and zero otherwise. Finally

$$
 \widehat{H(c\,{\cdot})}(X)=P_0(X^{1/(2c)})\qquad ((c,s)=1),
$$

where exponents use inverses modulo $s$. Indeed $H(y)$ is the parity of $2y\bmod s$, and the powers with exponents $1,3,\ldots,s-2$ of a nontrivial $s$th root $z$ sum to $1/(1+z)$ by a geometric sum.

Let $Z=X^{1/4}$ at odd levels and $Z=X^{1/8}$ at even levels. Up to the single indicator correction, the transformed reference is

| Cutoff | Transform |
|---|---|
| Odd boundary | $\sum_{w\mid T}P_0(Z^{1/w})$ |
| Odd midpoint or even boundary | $\sum_{w\mid T}W(Z^{1/w})$ |

Set $Z=z^T$ and replace $w$ by $T/w$. This choice is possible for any primitive $z$. For $T>1$ the second row is nonzero by (1), so the first must be nonzero too since the second is the first plus its square. Both contradict the zero real transform. For $T=1$ the first row is outside $\mathbb F_2$ even with the correction. The second row is also outside $\mathbb F_2$ since $W(z)=W(z^2)$ would force $z=z^2$ or $z^3=1$. This contradicts the gcd dependence proved above.

## 5. Checks and limits

[The endpoint checker](endpoints.cpp) compares each interior prefix with the first coordinate in each allowed period class, stopping only after every candidate is eliminated. With no periodic allowance the comparison is with 1. It uses integer floors and exact parity. The [log](endpoints.txt) includes every mixed level through 20,000, including those below the original H threshold.

[The independent formula check](audit_spectrum.py) evaluates actual floors and modular inverses and compares their transforms in $\mathbb F_2[X]/(\Phi_s)$. The [log](audit_spectrum.txt) covers 333 choices of levels and step, with sampled boundary and midpoint cutoffs. Some extra lower sums are tested even where the old-prime hypothesis fails, purely as identities for the displayed filters. [Lean](Spectrum.lean) checks the geometric sum, combination, collision and order obstruction. See [axioms](spectrum-lean.txt). The arithmetic reduction, block argument and computational bounds are outside Lean.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra endpoints.cpp -o /tmp/endpoints
/tmp/endpoints 20000 | diff - endpoints.txt
python3 -B audit_spectrum.py | diff - audit_spectrum.txt  # requires SymPy
cd ../../lean
lake env lean ../lucas-frontier/sieve/Spectrum.lean | diff - ../lucas-frontier/sieve/spectrum-lean.txt
~~~

H remains open for unbounded levels. Squarefree indices and vanishing sums in (1) need other arguments. These are limits of this deduction. No general solution of [Granville, §7](https://arxiv.org/abs/1212.6306) is claimed. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, implementation and writing. This draft awaits independent review.
