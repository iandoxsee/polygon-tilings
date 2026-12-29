# Projecting lower and discarding a bounded odd subgroup

**Proof draft for independent review.** Keep the assumptions of [the returning-prime proof](old-turn.md#1-more-precise-return-statement). Thus $P,Q$ are fixed coprime nonzero integers with complex roots of nontorsion ratio, $q\nmid PQ\Delta$ is an odd prime with first index $H$ having an odd prime divisor, $n=Hq^a$ with $a\ge2$, $N=n/2$ for $n\equiv2\pmod4$ and $N=n$ otherwise, and $A=\operatorname{rad}(N/q^a)$. Put $F=\operatorname{odd}(q-1)$.

**Simplest improvement.** For a witness at all sufficiently large cube-full indices, the [earlier corollary](old-turn.md) can replace its order test by
$$
 2^j\equiv-1\pmod F \quad\text{for some }j\ge0. \tag{1}
$$
In particular there is **no condition on the order modulo $q$**. Indeed project all the way to $m=q$, where the odd part of the real Galois group has order $F$. For cube-full indices, $A^3\le H\le q+1$, so $A=o(\sqrt q)$. The argument also applies with $a=2$ whenever $A=o(\sqrt q)$, including $Q\equiv2\pmod4$ and squarefree $N/q^a$.

We give a more flexible test below. The key step is to use several additive differences to isolate one copy of the signature inside a short sum of multiplicative translates.

![Two shifts move the first coordinate by one modulo five and preserve one of the two other residues](small-orbits.svg)

## 1. The orbit test

Take any $m=q^e$, $1\le e\le a$. Only when $Q\equiv2\pmod4$ and $N/q^a$ is squarefree do we require $e<a$. Let $b$ be a bounded odd divisor of $F$ such that
$$
 2^j\equiv-1\pmod{q^{e-1}F/b}
 \quad\text{for some }j\ge0 . \tag{2}
$$
A modulus of one imposes no condition. In the cyclic group $G_m=(\mathbb Z/m)^\times/\{\pm1\}$ let $D$ have order $d=b$ when $q\equiv3\pmod4$ and $d=2b$ otherwise. For each $u\in D$ other than the identity, take either representative and put
$$
 \Lambda_u=\{(x,y)\in\mathbb Z^2:y\equiv ux\pmod m\}.
$$
Let $\lambda$ be the minimum length of a nonzero vector over these lattices, taking $\sqrt m$ when $d=1$.

**Claim.** Along any such family with $q\to\infty$ and $A=o(\lambda)$ there is a witness at all sufficiently large indices. For $d>1$, a convenient sufficient condition is
$$
 A=o\big(m^{1/\varphi(2d)}\big). \tag{3}
$$
In fact each representative has some order $s>2$ dividing $2d$, unchanged modulo $q$ since $q\nmid 2d$. Thus $\Phi_s(u)=0\pmod m$, since every other factor of $X^s-1$ is a unit at $u$. On a nonzero lattice vector the integer $\Phi_s(y,x)$ is nonzero and divisible by $m$. Its absolute value is at most $(|x|+|y|)^{\varphi(s)}$, proving the bound.

**Cube-full examples of the criterion.** With $e=1$ and $q\equiv3\pmod4$ one may discard an odd subgroup of order three whenever present, since $\varphi(6)=2$. With $e=a\ge3$ one may use any bounded $b$ giving $\varphi(2d)\le8$ in (2), since $A\le(q+1)^{1/3}$. Here the power $q^{e-1}$ in (2) may be replaced by $q$, by raising the congruence to an odd power of $q$. The criteria at the prime and at the top level are alternatives.

For example, at $q=751$ the odd part $F=375$ fails (1), because $2^j=-1$ modulo 3 requires odd $j$ whereas modulo 5 it requires even $j$. But $b=3$ leaves $125$ and $2^{50}=-1\bmod125$. At $A=5$ the diagram shows two shifts for the three orbit representatives $1,72,73$. This illustrates the argument without a claim that this particular prime exceeds the threshold or returns for a specified sequence.

## 2. A constant orbit sum

Assume a witness is absent. We use the signature $Y$ of [the norm in §2](old-turn.md#2-a-prime-power-sign-vector) now projected to $m$. The sign comparison there works at every level chosen above. For $Q\equiv2\pmod4$ the reference trace still vanishes on removing one repeated prime above $m$. In particular at $m=q$ one can always remove a copy of $q$ since $a\ge2$. The odd valuation stays at the unique place over $q$ since the original norm prime has residue degree one. The relative degree is even because the cofactor has an odd prime. We therefore have the following facts.

* $Y$ is nonzero by the test against a nonsquare unit multiplier. The sum of the middle-third function over the support of $Y$ is constant under every multiplicative translate.
* On units, $Y$ is represented on at most five intervals partitioning $[0,m)$ by binary words of period $A$. Each word has even weight on each residue class modulo $\gcd(2,A)$ through a full period. Indeed each is a sum of translates of $[(y,A)=1]$, and $\varphi(\operatorname{odd}(A))$ is even since the odd part exceeds one.
* For each $h\in G_m$ the difference $v_h(y)=Y(hy)+Y(y)$ has zero autocorrelation.

Project the last assertion to the quotient by the subgroup of order $b$. Its odd part satisfies (2). The [cyclic self-pairing argument](self-pairing.md) gives zero sums of $v_h$ over each coset of $D$, after including the involution when present. Since this works for all $h$,
$$
 \sum_{u\in D}Y(uy)=c \qquad (q\nmid y) \tag{4}
$$
for a constant bit $c$. The representatives of $D$ are fixed throughout, using 1 for the identity. All arguments are reduced modulo $m$.

## 3. Two lattice facts

Each lattice above has determinant $m$. A shortest vector of length $l$ extends to a basis since it is primitive in the lattice. Subtracting a multiple of it from the other basis vector makes the latter's parallel component at most $l/2$, and its perpendicular component has length $m/l$. Since $l=O(\sqrt m)$ by pigeonholing points in a square, the basis lengths are $O(m/l)$.

Consequently for each $u\ne1$ we can choose integers $s_u,t_u$ with
$$
 t_u\equiv u s_u\pmod m,\qquad
 s_u\equiv1\pmod A,\qquad t_u\equiv0\pmod A,\qquad
 |s_u|,|t_u|\ll A m/\lambda=o(m).
$$
Indeed reduction of a basis modulo $A$ is invertible since $(A,m)=1$. Choose the required coefficients in $[0,A)$.

We also need a count with one residue fixed. In a rectangle with sides $L_1,L_2$, points of any translate of $\Lambda_u$ having prescribed first coordinate modulo $A$ number at most
$$
 O\left(1+\frac{L_1+L_2}{\lambda}+\frac{L_1L_2}{Am}\right). \tag{5}
$$
They form part of a lattice coset of determinant $Am$, since the first-coordinate projection is onto. If they are collinear use the spacing $\lambda$. Otherwise triangulate their convex hull using every point as a vertex. There are at least the number of points minus two triangles and each has area at least $Am/2$. Splitting cyclic intervals at a wrap costs only a constant factor.

## 4. Every macroscopic piece vanishes

If $d=1$, (4) makes $Y$ constant on units. Some piece has length at least $m/5$ and realizes each residue modulo $A$ on units since $(q,A)=1$ and $m/A\to\infty$. Its word cannot be constant one, contradicting nonvanishing. Suppose henceforth $d>1$.

For the translation $T_s f(y)=f(y+s)$ apply
$$
 \mathcal D=\prod_{u\in D,\ u\ne1}(1+T_{s_u})
$$
to (4), using only $y$ such that every shifted argument remains a unit. Fix an interval of length at least $\epsilon m$ for some fixed $\epsilon>0$, and let $f$ be its word. Take $y$ in its middle half with any prescribed residue $z\pmod A$. All the shifts in $\mathcal D$ total $o(m)$ in absolute value. The identity term of (4) then contributes $(1+T_1)^{d-1} f(z)$.

For each other term indexed by $u$, pair every shifted argument with the one differing by $s_u$. In the $u$ coordinate this moves by $t_u$, a multiple of $A$. The contributions cancel unless the first of the two arguments is within $|t_u|$ of a boundary, including the cyclic wrap. For each of the boundedly many such tests, (5) with sides $m$ and $2|t_u|+1$ excludes only $o(m/A)$ candidates. The requirement that all shifted arguments be units costs $O_d(1+m/(Aq))$ choices by the Chinese remainder theorem. There are $\gg_\epsilon m/A$ candidates, so a valid one exists at **every** residue $z$.

The constant in (4) is killed by $\mathcal D$. Hence $(1+T_1)^{d-1}f=0$ everywhere. Raising the exponent to a sufficiently large power of two gives $T_{2^j}f=f$ by characteristic two. Its period thus divides $\gcd(2,A)$ since $A$ is squarefree. Each class of this modulus contains an odd number of positions in a period of length $A$. The even-weight property in §2 forces $f=0$.

## 5. The remaining support

Let $L$ be the length of the longest piece containing a marked unit, meaning one with $Y(y)=1$. The preceding argument gives $L=o(m)$. Thus $c=0$ in (4) since the union of the preimages of all marked pieces has size $O_d(L)$, smaller than $\varphi(m)$. In a longest marked piece take the residue modulo $A$ of a marked unit. At least $L/A-O(1+L/(Aq))$ unit positions there have this residue and are marked. Each of these positions must have a marked image under at least one $u\ne1$ in (4). Applying (5) with both sides $L$ and summing over the bounded number of choices gives
$$
 L/A\ll_d 1+L/(Aq)+L/\lambda+L^2/(Am).
$$
Since $A=o(\lambda)$ and $L=o(m)$ this implies $L=O_d(A)$. Each rectangle of two marked pieces now has diameter less than $\lambda$, hence contains at most one point of each $\Lambda_u$. Thus only a bounded number of units are marked.

The middle-third test from §2 is now impossible by the [moving-cutoff lemma](moving-cutoffs.md). It yields a nonempty bounded sum of translates with constant parity on units modulo $m$, whose least repeated prime is at least $q$ when one exists. There are no ties at one third for large $q$, and the middle third is the complement of a nonconstant centered interval.

This proves the claim. For the cube-full statements use [the complex Padé result](complex-pade.md) to leave only returns with at least two distinct odd prime factors. A bounded largest prime leaves fixed prime support. The earlier [height result](free-prime.md) rules out those unbounded indices.

## Diagnostics and a limitation

Run `python3 -B audit_small_orbits.py` and compare [the output](audit_small_orbits.txt). For each displayed level and range, the script takes the first working $b$ from $1,3,5,7,9$, enumerates the possible radicals from divisors of $q\pm1$ with odd prime factors, and uses all ordered pairs of cutoffs modulo $Am$. A dictionary counts pairs with the required orbit parity and the Legendre bits at odd unit multipliers through 127 or through the end of one period. The scans use formal cutoff pairs, without requiring that they arise from Lucas coefficients. None survive on the 62 grids with $A^3\le q+1$.

There are survivors outside that range. For instance take $q=m=73$ and $A=37$. The cutoff pair $36,0$ gives $Y$ identically one since every position through 36 is a unit modulo 37. Thus the [full-list formula](windows.md#1-what-a-missing-witness-would-imply) gives every required Legendre bit and (4) holds. Here $2^3=-1\bmod9$, so the prime-level order test passes. This is a caution about using the sign test without the size hypothesis. It is not an arithmetic counterexample.

Ian Doxsee used Astra 6.3 extensively. This proof is on paper pending independent review.
