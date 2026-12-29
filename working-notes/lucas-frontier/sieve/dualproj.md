# Eliminating the cutoff vector at a repeated prime

**Draft for review.** Assume $P,Q$ are coprime nonzero integers with $Q\equiv2\bmod4$ and $P^2<4Q$. Define $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. A witness at $n$ is a prime outside the discriminant dividing $U_n$ to odd order and dividing no earlier positive-index term.

Take different odd primes $p,r$, with $p\ge7$, $r\not\equiv\pm1\bmod p$. Write $N=p^a r^b$, $a\ge2$, $b\ge1$. Here $p$ denotes the **repeated** prime and may be either the smaller or the larger one.

**Proposed result.** The period test in §1 at $p$ alone implies witnesses at both $N$ and $2N$. It allows a prime returning from an earlier term. The test succeeds for every $7\le p\le5000$ except $13,17,29,37$. Checking the two prefixes only for those exceptional digits gives no solutions, independently of [the earlier test](odd-pairs.md). Thus the combined result works through 5000, with $r$ and both exponents unbounded. There is no proposed general proof that the test succeeds for all sufficiently large primes.

**Idea.** Looking down from $N$ to $p$ shows that the base floor in each family of slopes is a constant plus a possible Legendre bit. The remaining crossings count a vector of positions modulo $p$. The single and paired slopes use two commuting sums of translates of this same vector. Apply the sums in the opposite order and add. The unknown vector disappears, leaving a question about periods of a completely explicit function. No signature-rank estimate is required.

![Two commuting sums of translates eliminate the unknown vector](dualproj.svg)

The [product argument](support.md) extends the cancellation to arbitrarily many other prime factors under an order hypothesis.

## 1. The period test

Work over $\mathbb F_2$ on $\mathbb F_p^\times$. Write $T_u f(x)=f(ux)$, $h=(p-1)/2$, $H(x)=[x\bmod p>h]$, $I(x)=H(1/x)$ and $\lambda$ for the Legendre bit, one on nonsquares. Take $1\le g<h$ and $e=0,1$ and define
$$
 S=\sum_{i=1}^g T_i,\qquad O=\sum_{j=-h}^{-h+g+e-1} T_j,\qquad
 V_{g,e}=O I+ S(1+T_2) I + O S H .
$$
The symbol 1 on operators means the identity. For **every** such pair, test that
$$
 (1+T_c)V_{g,e}\notin \langle\mathbf1,\lambda\rangle
 \quad\text{for every }c\not\equiv\pm1\bmod p. \tag{1}
$$
We will prove that under failure of a witness, for some such pair,
$$
 (1+T_{1/r})V_{g,e}=E(g+e)\lambda+\text{constant}, \tag{2}
$$
where $E$ is the valuation parity of the potential old prime. Thus one can specialize (1) to a particular $r$ and omit $\lambda$ whenever the arithmetic excludes that prime. Condition (1) simultaneously treats every possible other prime.

## 2. Two projections of the sign comparison

Suppose a witness is missing. Use the [arithmetic inputs](compression.md#arithmetic-inputs) and a common prefix cutoff $0\le k<N/2$. At most a place of residue degree one above the larger prime can contribute odd valuation, and that prime must have the complementary prime power dividing one of its two neighbors. If $r>p$, this is excluded by $r\not\equiv\pm1\bmod p$. If $p>r$ the old prime can only be $p$, requiring $r^b\mid p\pm1$. Let $E=0$ when absent.

Put $M=N/p$. At the top level take positive even lifts $t$ of nonzero residues modulo $p$ and slopes
$$
 R_t=1+tM,\qquad R'_t=2R_t+N.
$$
All are odd units. For either family the real prefix sum plus the reference
$$
 F(R)=\sum_{\substack{1\le j\le k\\(j,pr)=1}}\lfloor Rj/N\rfloor,\qquad
 J(R)=\sum_{w\mid pr}[2(R^{-1}\bmod (N/w))>N/w]
$$
must be constant in $t$. Indeed the only possible old place sees a root of unity of order $r^b$ and the slope in each family is fixed modulo $2r^b$. These comparisons at mixed odd levels also apply to the suffix at $2N$, since the full bit is zero.

At the lower level $p$ test the units in [the old-prime sign equation](windows.md#1-what-a-missing-witness-would-imply). Removing a repeated copy of $p$ kills the reference trace while leaving a multiple of $p$. The relative degree $p^{a-1}\varphi(r^b)$ is even, so the same prefix applies. At an old place the unit of conductor $p$ reduces to its multiplier. Define the **oriented** vector
$$
 A(z)=\#\{1\le j\le k:(j,pr)=1,\ j\equiv z\bmod p\}\pmod2.
$$
For every positive odd $u$ prime to $p$ the lower law gives
$$
 \sum_z A(z)\big(H(uz/2)+H(z/2)\big)=E\lambda(u).
$$
In fact $H(y/2)$ is the parity of $y\bmod p$, so the parenthesis is $\lfloor uz/p\rfloor+\lfloor z/p\rfloor$ modulo two. Thus for any $v\ne0\bmod p$,
$$
 \sum_z A(z) H(vz)=E\lambda(v)+\text{constant}. \tag{3}
$$
This uses the full lower sign law even when the sign space has large deficiency.

## 3. Counting from the two starts of a block

Set
$$
 g=\lfloor k/M\rfloor,\qquad e=\lfloor2k/M\rfloor-2g,\qquad x=-1/t\bmod p .
$$
Temporarily allow $g=0,h$. Then $0\le g+e\le h$. Write $D=(1+T_{1/r})H$ and $P_0=(1+T_{1/r})I$. In this section equality up to a constant means a bit independent of $x$.

For the first family,
$$
 \lfloor R_t j/N\rfloor=\lfloor tj/p\rfloor+
 \sum_{1\le i\le j/M}[tj\equiv-i\bmod p].
$$
The first floor has parity $H(tj/2)$ since $t$ is even. Its total is $E\lambda(x)$ up to a constant by (3). For fixed $1\le i\le g$ the crossings count the class $ix$ from $iM$ through $k$. A whole block of length $pr$ contains $r-1$ units in each nonzero residue class modulo $p$, an even number. As $pr\mid M$, the count equals $A(ix)$.

Pairing the two slopes cancels all even heights of the second expansion. The two base floors together have fixed total by (3), and the additional integer $j$ is fixed as well. At odd height $2j-1$ the class is $(j-1/2)x=(j-h-1)x$ for $1\le j\le g+e$. Its count begins just after a block midpoint since $M/(pr)$ is odd. Thus its contribution is the count through $k$ plus the count through the first midpoint. At $z$ the latter is
$$
 [z\bmod p\le h]+[(z/r)\bmod p\le h]+\text{constant}
 =D(z)+\text{constant}.
$$
Indeed remove the multiples of $r$ from the integers through $(pr-1)/2$, using $\lfloor(pr-1)/(2r)\rfloor=h$.

For the references the terms with $p\mid w$ are fixed. For $w=1,r$ the inverse of $R_t$ modulo $N/w$ is $1+(-wt\bmod p)M/w$ since $N\mid M^2$. Here $M/w\ge p$, so its upper-half bit is $H(-wt)=I(x/w)$. The inverse of $R'_t$ is the modular half of this integer. Its upper-half bit is one precisely when the integer is odd, giving $1+I(2x/w)$. Summing over $w$ gives $P_0$ for the first family and $(1+T_2)P_0$ for the paired family, up to constants.

Consequently
$$
 S A=P_0+E\lambda+\text{constant},\qquad
 O(A+D)=(1+T_2)P_0+\text{constant}. \tag{4}
$$
The first equation excludes $g=0$, since otherwise $P_0$ is an affine function of $\lambda$, making $(1+T_2)P_0$ constant. This is impossible by the quarter-interval argument below. For $g=h$, $S A(x)=\sum_z A(z)(1+H(z/x))=E\lambda(x)+\text{constant}$ by (3), again impossible.

**Quarter intervals.** If $(1+T_2)P_0$ is constant, then $B(y)+B(ry)$ is constant for $B(y)=H(y)+H(2y)$, by taking $y=1/(2x)$. The zero set of $B$ consists of $\{\pm1,\ldots,\pm d\}$, $d=\lfloor p/4\rfloor$. Preservation of this set forces $r^2=1$ by comparing sums of squares, since $d(d+1)(2d+1)/3$ is nonzero modulo $p$. Exchanging it with its complement requires $p=4d+1$. Comparison of second and fourth powers then gives $r^2=r^4=-1$ modulo $p$, impossible. Indeed the totals over all nonzero residues vanish and the fourth moment of the set is $d(d+1)(2d+1)(3d^2+3d-1)/15$, nonzero since the last factor is $-25/16$ modulo $p$ and $p\ge7$.

Finally apply $O$ to the first equation of (4) and $S$ to the second, and add. Multiplicative translations commute, so $A$ cancels. Each translate of $\lambda$ differs from it by a constant. This gives exactly (2).

## 4. Checking periods

For fixed $g,e$ the set of all $c$ violating the nonmembership condition in (1), now including $\pm1$, is a subgroup of $\mathbb F_p^\times$. This follows because $\langle\mathbf1,\lambda\rangle$ is stable under translations, and negation complements each of $H,I$, adding only constants. Any nontrivial subgroup modulo $\{\pm1\}$ contains a subgroup of prime order. If $v$ is a primitive root, it therefore suffices to check $v^{h/\ell}$ for every prime $\ell\mid h$.

[The script](dualproj.py) represents the rows in primitive-root order by bits. Start with $S H=O H=V_{0,0}=0$. To go from $(g,0)$ to $(g,1)$ add $T_{g-h}(I+S H)$ to $V$ and update $O H$. Then to reach $(g+1,0)$ add $T_{g+1}((1+T_2)I+O H)$ and update $S H$. Thus each new digit requires only shifts and additions, followed by the period tests.

For an exceptional $p,g,e$ restore the actual shape of $A$. Up to an additive constant,
$$
 A(z)=[z\bmod p\le u]+[(z/r)\bmod p\le v],\qquad
 u=k\bmod p,\quad v=\lfloor k/r\rfloor\bmod p.
$$
This follows by removing multiples of $r$ from the unrestricted counts through $k$. The discarded constant contributes only constants in (3) and (4). Allow $u,v$ independently from $0$ through $p-1$, all $r$ modulo $p$ except $0,\pm1$, and both values of $E$. No choice satisfies (3) and both identities in (4), even up to arbitrary constants.

A direct check at primes through 43 uses all possible shifts and evaluates the original sums defining $V$. A second check compares the elimination identity with the original top floors and inverse bits at selected prime powers and cutoffs, before assuming the arithmetic sign laws. [Output](dualproj.txt).

~~~sh
python3 -B dualproj.py | diff - dualproj.txt  # requires SymPy
~~~

The identity (2) gives a necessary condition for failure. A collision alone does not give a missing witness. The proof uses the linked comparison and remains to be formalized. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, writing and checks. No priority claim is made.
