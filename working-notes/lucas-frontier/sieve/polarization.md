# A finite character row annihilates every ordinary class

**Proof draft for independent review.** The [earlier annihilator](annihilator.md#2-a-simultaneous-annihilator-including-even-degree) pairs a residue row with one ideal class, both obtained from the same prime. Polarization allows us to separate them. The key is that conjugation moves the row and the class in **opposite directions**. At prime conductor the result works with the row of any finite prime whose bit kills signs, even if its class is unknown.

At 277 a single row already forces the square ratio at doubling. The earlier sign and digit rows alone did not give this implication. The previous [class-group certificates](ratio-last.md) went on to recover all ratios through 2999 by additional arguments. This note reduces what we need for one ratio and gives a general criterion. It does not increase the universal range.

![Conjugating only one input rotates its two contributions in opposite directions.](polarization.svg)

## 1. The statement

Take $N>2$ odd, $K=\mathbb Q(\zeta_N)^+$, $G=\operatorname{Gal}(K/\mathbb Q)$, $A=\mathbb F_2[G]$ and $C=\operatorname{Cl}(K)/2\operatorname{Cl}(K)$ for the ordinary class group. Let $f>1$ divide $N$ and $a$ be positive odd and coprime to $f$. Use the real unit
$$
             u=E_a(\zeta_f),\qquad E_a(Z)=Z^{(1-a)/2}\frac{1-Z^a}{1-Z}.
$$
Let $\lambda$ be any binary linear functional on the units of $K$ modulo squares and signs. Define the row
$$
                  b_\lambda=\sum_{\sigma\in G}
                      \lambda(\sigma^{-1}u)\,\sigma.
$$
Write $F=\mathbb Q(i,\zeta_N)$. When $\lambda$ vanishes on unit classes becoming squares in $F$, we have
$$
            (g^2-1)b_\lambda C=0\qquad(g\in G).                        \tag{1}
$$
For unrestricted $\lambda$ insert one extra factor $g-1$ in (1). If $G$ is cyclic, for every $\lambda$ we have **$b_\lambda C=0$**. In particular this holds for every odd prime conductor. One may use a nonsquare bit at any odd place where $-1$ is a square, or the difference of any two bits taking the same value at $-1$.

## 2. Pairing a row with its class

Let $H$ be the elementary abelian 2-class field for $C$, split at the real places. Identify its Galois group over $K$ with $C$ by the Artin map. Put
$$
        F=\mathbb Q(i,\zeta_N),\qquad
        T=HF(\sqrt{\sigma u}:\sigma\in G),\qquad U=\operatorname{Gal}(T/F).
$$
The real quadratic subfield of $F/K$ is $K(\sqrt{4-\eta^2})$, $\eta=\zeta_N+\zeta_N^{-1}$. It is ramified over two. Indeed $K(\zeta_N)/K$ is unramified there while $K(i)/K$ ramifies, so the product character is ramified. The other two quadratic subfields are imaginary. Thus $H\cap F=K$ and $x:U\to C$ given by restriction is onto. Of the three nontrivial square classes in $K^\times/K^{\times2}$ becoming squares in $F$, one is $-1$ and the other two are represented by $\pm(4-\eta^2)$. All are invariant under $G$ because $F/\mathbb Q$ is abelian. At prime conductor the latter two have valuation one above the conductor, so cannot be represented by units. At composite conductor they can be units.

For $\rho\in U$ let $b(\rho)$ be the row from its signs on square roots of the conjugates of $u$. Both $x,b$ are binary linear, and
$$
                          b(\rho)x(\rho)=0.                           \tag{2}
$$
Here are the details of the [auxiliary-unit argument](missing-characters.md#2-the-auxiliary-unit), in the style of Thaine. Chebotarev in the abelian extension $T/K$ gives a degree-one prime $\mathfrak l$ with Frobenius $\rho$, over a rational prime $\ell\nmid 2Na$. Indeed the higher-degree primes have density zero. Since $\rho$ fixes $F$, we have $\ell\equiv1\bmod4N$ and $[\mathfrak l]=x(\rho)$. In $K(\sqrt\ell)$ take the unit
$$
          \delta=\prod_{t\in(\mathbb F_\ell^\times)^2}
                         E_a(\zeta_f\zeta_\ell^t).
$$
The square multipliers permute the factors and inversion of $\zeta_f$ preserves the product since $-1$ is a square modulo $\ell$. This proves field membership by the quadratic subfield formula. The norm over $K$ is $E_a(\zeta_f^\ell)/E_a(\zeta_f)=1$ by multiplication over all nonzero $t$. By Hilbert 90 write $\delta=\beta/\tau\beta$ with $\tau$ the nontrivial automorphism over $K$.

The ideal of $\beta$ is invariant. At unramified places its norm has even valuations by pairing split primes and accounting for residue degree two at inert ones. The only ramified primes lie over $\ell$. Above $\sigma\mathfrak l$, reduction of $\delta$ gives $u^{(\ell-1)/2}$, the sign recorded by the $\sigma$ entry of $b(\rho)$. Equally the sign is $(-1)^{v(\beta)}$, since $\sqrt\ell$ is a uniformizer negated by $\tau$ and $\tau$ fixes residues. The norm ideal is principal, which proves (2).

## 3. Separating the two inputs

Write $x=x(\rho),y=x(\rho')$, $b=b(\rho),b'=b(\rho')$. Apply (2) to $\rho\rho'$ and subtract (2) for the individual inputs:
$$
                           b y=b' x.
$$
Conjugate **only** $\rho$ by a lift of $g\in G$ to $T/\mathbb Q$. Such lifts exist since all fields were defined by Galois-stable data. Equivariance of the Artin map replaces $x$ by $gx$. The new bit at $\sigma$ is the old bit at $\sigma g$, since $g^{-1}\sigma^{-1}=(\sigma g)^{-1}$. Hence the new row is $g^{-1}b$. Using the preceding identity twice gives
$$
                 g^{-1}by=b'gx=gby.
$$
As $y$ ranges over $C$ this proves (1) for every available row. For a general $\lambda$, precompose it with $g-1$ on units. The resulting functional kills every class becoming square in $F$ since these classes are invariant under $G$. Kummer theory makes that difference an available row. This gives the stated extra factor since precomposition by $g-1$ multiplies the row by $g-1$.

If $G$ is cyclic with generator $g$, then $g-1$ acts invertibly on $C$. Otherwise the dual would contain a fixed nontrivial character. Its quadratic extension over $K$ is Galois over $\mathbb Q$, with central kernel and cyclic quotient, hence abelian. The extension is totally real and unramified over $K$. For the prime conductor used below, its inertia at that prime has order $|G|$, and the fixed field of inertia gives a nontrivial extension of $\mathbb Q$ unramified everywhere, impossible by Minkowski. For general odd $N$, its conductor divides $N$ by the local conductor bound for unramified extension over a cyclotomic field. Indeed every local character on inertia factors through inertia in $K$, so is trivial on the image of the local principal units of level $v_p(N)$ by local reciprocity. Kronecker–Weber now gives containment in $K$, again impossible. Thus one can cancel both $g-1$ and $g^2-1=(g-1)^2$ on $C$.

[PolarizedRows.lean](PolarizedRows.lean) checks the polarization, the invariance under two successive rotations and the conclusion when the rotation has no nonzero fixed class. Its inputs include the self-pairing identity, the inverse rotation of rows and surjectivity onto the class space. From the project at `../../lean` run `lake env lean -DwarningAsError=true ../lucas-frontier/sieve/PolarizedRows.lean`. Lean 4.24.0 reported only `propext` and `Quot.sound` for the three declarations. The number-field arguments supplying the inputs remain on paper.

## 4. What this forces for Lucas sequences

Let $p\ge17$ be prime and use the result in $K=\mathbb Q(\zeta_p)^+$ with $G=\langle g\rangle$ of order $d=(p-1)/2$. For coprime nonzero integers $P,Q$ with nontorsion characteristic-root ratio suppose $Q\not\equiv2\bmod4$. At $p$ or $2p$ set $s=1$ or $-1$ respectively,
$$
 \eta_j=\zeta_p^j+\zeta_p^{-j},\quad c=0\ \text{for even }PQ,\quad
 c=\pm1,\ c\equiv sQ\bmod4\ \text{otherwise},\quad
 V_j=\frac{P^2-2Q-sQ\eta_j}{1+c\eta_j}.
$$
Here $V_j$ denotes the adjusted factor, not a companion term.

If there is no first prime outside the discriminant to odd order, every $V_j/V_1$ has even valuations, is a unit square modulo four at two and is totally positive. These are exactly the [finite-place argument](block-dichotomy.md#3-keep-only-the-largest-prime-in-the-field), the [two masks](two-masks.md#4-implications-for-lucas-sequences) for even $PQ$ and the [shifted sign comparison](prime-signs.md) for odd $PQ$. For real roots and even $PQ$ positivity follows directly. Thus its square class represents a character on $C$.

Let $h\ge1$ be such that $g^h-1$ acts by zero on $C$. It kills the dual as well, since the inverse operator $g^{-h}-1$ also kills $C$. Hence for each $v\in\langle g^h\rangle$ the ratios $v(V_j/V_1)/(V_j/V_1)$ are square. This means the class of $vV_1/V_1$ is fixed by all of $G$. Since this class is itself in the dual of $C$, it vanishes by invertibility of $g-1$. In particular the **single doubling ratio** $V_2/V_1$ is square if $\sigma_2$ lies in this subgroup.

The very same conclusion holds for the adjusted **block** ratio $A_2/A_1$ of the [block theorem](block-dichotomy.md#3-keep-only-the-largest-prime-in-the-field) at $M,2M$ with $M$ odd of largest prime $p$, provided the adjusted factors have matching real signs. Indeed the $A_i$ are conjugates in $K$ and their ratios give characters on $C$ by that theorem. This applies to arbitrarily many smaller factors and arbitrary exponents within the support, with positivity automatic for real roots and even $PQ$.

At $p,2p$ the doubling ratio alone suffices in the depth-two case at $-1$ of the [paired argument](paired.md). Every quartet there has indices $1,2,m,2m$ with $m$ a power of two. Its square ratios follow by conjugating the doubling ratio and multiplying along the orbit. Thus the paired contradiction applies when $P$ is odd and either $Q\equiv5\bmod8$ at $p$ or $Q\equiv7\bmod8$ at $2p$, subject to the doubling criterion. We do not infer the other centers from that one ratio.

## 5. A finite row in practice

Write $g=\sigma_a$ for a primitive root $a$ modulo $p$, chosen odd. Identify $g$ with $X$ and take an auxiliary prime $\ell\equiv1\bmod4p$ and a primitive $p$th root $z\bmod\ell$. Use the single row
$$
  b(X)=\sum_{j=0}^{d-1}
      [E_a(z^{a^{-j}})\text{ is nonsquare modulo }\ell] X^j.
$$
Because $\ell\equiv1\bmod4$, this residue character kills signs. Compute $D=\gcd(b,X^d+1)$ over the binary field, stripping all $X+1$ factors from the result since $g-1$ acts invertibly. By Bézout, $D(g)$ kills $C$. Therefore $h$ may be the least positive integer such that $D$ divides $X^h+1$.

The [check](audit_polarization.py) gives $D=X^2+X+1$ in all five rows. Here $j_2$ is the discrete logarithm of the doubling *index*, meaning $a^{j_2}=\pm2\bmod p$ with $0\le j_2<d$.

| $p$ | $a$ | $\ell$ | $z$ | Sign and digit period | Finite row period | $j_2$ |
|---:|---:|---:|---:|---:|---:|---:|
|277|5|1109|16|6|3|9|
|397|5|6353|5146|6|3|45|
|1777|5|7109|16|6|3|288|
|1789|19|42937|23657|6|3|99|
|2797|5|44753|39088|6|3|361|

The subgroup now includes doubling directly at the first four primes. The earlier period already did at 1777. At 2797 the new period still misses doubling.

For comparison the code recomputes the [old rows](annihilator.md#1-the-claim) independently. Modulo two the digit of $E_a$ is $Z^a/(1+Z^a)+Z/(1+Z)$ by the doubling formula. At a primitive $p$th root the second term is the sum of the even powers from two through $p-1$. The traces $\eta_j$ form a binary basis modulo two, and the coefficients at $\eta_1$ in the inverse translates thus give one row whose translates generate all digit rows. The sign bit at a positive representative $r$ of $a^{-j}$ is $\lfloor ar/p\rfloor\bmod2$.

Run `python3 audit_polarization.py` with SymPy. This verifies the row calculations only. The Hilbert class field, Chebotarev, Kummer and Hilbert 90 inputs are standard, as in Neukirch, *Algebraic Number Theory*, and Washington, *Introduction to Cyclotomic Fields*. The arguments need independent review. No claim of priority is intended. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted in the research, checks and writing.
