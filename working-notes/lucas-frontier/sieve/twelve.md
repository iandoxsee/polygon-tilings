# A splitting prime can replace a class-number calculation

**Computer-assisted proof draft.** Fix coprime nonzero integers $P,Q$ with distinct roots of $X^2-PX+Q$ of nontorsion ratio. Write $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$. A witness at $i$ first divides the sequence there, lies outside $P^2-4Q$, and has odd valuation there.

**Claim.** There is a witness at every index
$$
  2^a\prod_{p\mid N}p^{b_p},\qquad a\ge0,\quad b_p\ge1,
$$
for the twelve odd squarefree supports in the table below. Together with the [earlier proof draft](composite-halves.md), this covers all 108 odd squarefree composite supports from 21 through 499. Both signs of the discriminant are allowed. There is no size cutoff on the exponents.

**Combined range.** The [base count](count_bases.py) gives all 469 indices from 31 to 499, and also 500 by sampling 50. This calculation assumes the [small bases](PrimeBases.lean), [prime tables](half.md), [two prime-orbit calculations and remaining gaps](orbits.md), [last four](last-four.md) and both composite tables. It checks the sampling bookkeeping only. The [second tangent](curvature.md) supplies the last two even-coefficient inputs at 277 and 349.

The main new step is an alternative to computing a class group. In five rows it suffices to find **one** split prime where a particular quadratic radical fails to split. The same prime must also force square ratios between two sets of branches. The field argument in §3 works in arbitrary degree under its group hypotheses.

![At 145 a split prime distinguishes two possible square classes](twelve.svg)

## 1. The data

Use $K=\mathbb Q(\zeta_N)^+$ and $\eta_i=\zeta_N^i+\zeta_N^{-i}$. Let $d=[K:\mathbb Q]$. The entries $\tau,b$ are multipliers modulo $N$, acting by permuting trace indices. Here $\tau$ has odd order $r$ and acts only at the indicated prime $q$, meaning $\tau\equiv1\pmod{N/q}$. For the second orbit, R denotes a relative unit rank, C the central extension argument and T the cubic argument.

| $N$ | $q$ | $\tau$ | $r$ | $b$ | Second orbit | Split prime $l$ |
|---:|---:|---:|---:|---:|:---:|---:|
|145|29|16|7|86|C|5801|
|183|61|34|5|4|T|367|
|205|41|16|5|81|C|13121|
|221|13|35|3|103|C|15913|
|301|43|36|3|44|R| |
|305|61|196|3|16|R| |
|377|13|146|3|53|R| |
|407|37|100|3|38|R| |
|435|29|16|7|31|C|13921|
|445|89|16|11|266|C|7121|
|473|43|78|7|130|R| |
|489|163|58|3|40|R| |

Assume failure at $N$ or $2N$, setting $s=1,-1$ respectively. Write
$$
 z=s(P^2/Q-2),\qquad D_i=sQ(z-\eta_i).
$$
By the [norm argument](composite-halves.md#2-the-ratio-test), $D_1$ has even ideal valuations except possibly at one place of degree one over the largest prime $u\mid N$. That exception requires $N/u\mid u\pm1$. In all rows permitting the exception, $u=q$, so $\tau$ fixes all places above it.

Use the [relative index lemma and corollary](orbit_index.md) for $\tau$. We use $L$ for the dyadic digit and $S$ for the vector of negative real signs. The program checks the joint rank $d-d/r$. A class is called moving if the sum of its $r$ translates is zero in the square-class group. The pair $(L,S)$ detects all moving classes with even valuations.

For $Q\equiv2\pmod4$, the digit of $D_1/D_\tau$ is $\eta_1^2+\eta_\tau^2$ modulo two. Its signs are obtained by adding the signs of $D_1$ to their $\tau$-translate. In decreasing trace order the negative signs of $D_1$ form a prefix or a suffix. Since complements give the same sum we need only prefixes. No prefix gives a pair in the moving unit span, which excludes this case.

Otherwise set $\lambda_i=1$ if $4\mid Q$ or $2\mid P$, and $\lambda_i=1+c\eta_i$ with $c=\pm1$ congruent to $sQ$ modulo four if $P,Q$ are odd. The factors $1\pm\eta_i$ are units except possibly above $q$ for $N=183,489$, by factoring $1\pm X+X^2$ at $X=\zeta_N^i$. In those two rows $\tau$ is in inertia at $q$. Thus
$$
 V_i=D_i/\lambda_i,\qquad V_1/V_\tau
$$
give a ratio of even valuations in every row. The digits of $V_i$ are all the same by reduction modulo four. Testing the prefixes for this ratio as above gives an extra conclusion in every row. Each viable prefix makes the signs **of $V_1$ itself** constant across embeddings. Thus $V_1/V_\tau$ is square by the relative corollary. All $V_i$ have the same class within each $\tau$-orbit.

## 2. Passing between the two orbits

We need $W=V_1/V_b$ to be square. It is totally positive and has zero dyadic digit. We first check all its valuations are even.

In rows C and T, $b$ acts only at $q$. In R rows either the exceptional place cannot occur, or $b$ fixes every place over $q$, or $N=301,473$. For these last two rows, $q=43$, $d$ is even and the $\lambda_i$ are units. The rational norm of $V_1$ is positive because its signs are constant. Its digit is zero because its conjugate digits agree. Thus it is congruent to one modulo four. Every valuation except possibly at 43 is even, and $43\equiv3\pmod4$, so that valuation is even too. The possible exceptional place has residue degree one and is unique among those dividing $D_1$. This proves the required parity. The argument also works for other returning primes congruent to three modulo four under these norm hypotheses.

In each R row, $b$ acts only at one prime and has odd order $H$. The program checks the required relative rank $d-d/H$. Since $W$ is moving under $b$, the relative corollary proves it square.

In the six remaining rows put $k=K^{\langle\tau\rangle}$. The class of $W$ is fixed by $\tau$ and represented by $w=N_{K/k}W$, since $r$ is odd. This $w$ defines a quadratic extension of $k$ unramified everywhere, or is square. Indeed it is totally positive, of even valuations and a square modulo four at the dyadic places by $L(w)=0$. After dividing by a unit square the latter gives $1+4a$, so a root of $X^2+X-a$ suffices.

We also know that $w$ is locally square at every place above the indicated split prime $l$. To see this, take a primitive $N$th root in $\mathbb F_l$ and form all traces. For every $z\in\mathbb P^1(\mathbb F_l)$ record the quadratic characters of $(z-\eta_i)/\lambda_i$, ignoring zero numerators and interpreting the numerator as one at infinity. The unknown scalar in $V_i$ does not affect equality. Require constancy within each orbit, as proved above. The exhaustive test in [twelve.py](twelve.py) leaves only $2,-2,\infty$ when $\lambda_i=1$, and $-c$ when $\lambda_i=1+c\eta_i$. None is a branch. In every case all orbits have the same character. Since the two integers giving the numerator and denominator of $z$ are coprime, the ratios $W$ and all their translates are units and squares locally, as required.

## 3. A central quadratic extension test

Here is the general argument for rows C. Assume $G=\operatorname{Gal}(k/\mathbb Q)$ is an abelian 2-group with $\dim_{\mathbb F_2}G/2G=2$. Assume also $[K:k]$ odd, with $K$ as above. Suppose $k$ contains $\sqrt p,\sqrt h$ for distinct primes $p,h\equiv1\pmod4$ dividing $N$. Choose integers $A,B$ with $A^2-pB^2=h$. Suppose $l\equiv1\pmod{8N}$ is prime and $A+B\sqrt p$ is nonsquare modulo $l$ at either root of $p$.

**Lemma.** Every everywhere-unramified quadratic character of $k$ trivial above $l$ is trivial. Here unramified includes splitting at all real places.

**Proof.** If the group of such square classes is nonzero, the span of the conjugates of any nonzero class contains a nonzero $G$-fixed class. Indeed the nonzero vectors are odd in number and every nontrivial orbit has even size. Write $E/k$ for this quadratic extension. Then $E/\mathbb Q$ is Galois, with central kernel of order two over $G$.

It cannot be abelian over $\mathbb Q$. Ramification would be tame and confined to primes dividing $N$, so the abelian conductor would divide $N$. As $E$ is totally real, Kronecker–Weber would give $E\subseteq K$, impossible by odd degree. Thus the commutator of lifts defines a nonzero alternating pairing on $G/2G$ with values in $\mathbb F_2$. There is only one such pairing in dimension two.

Put $a=A+B\sqrt p$. The radical extension $k(\sqrt a)$ realizes that same pairing. In fact an automorphism reversing $\sqrt p$ and fixing $\sqrt h$ sends $\sqrt a$ to $\pm\sqrt h/\sqrt a$. One reversing $\sqrt h$ and fixing $\sqrt p$ sends it to $\pm\sqrt a$. Both sign changes exist in $G$. Their lifts anticommute on the radical, so it cannot already belong to $k$. These formulas also give normality.

If $E=k(\sqrt v)$, it follows that $k(\sqrt{va})/\mathbb Q$ is abelian. The commutators cancel on the product. Its conductor divides $8N$. Indeed the radical of $a$ can ramify only over $2h$ by its norm, and odd ramification is tame. At two the inertia has order at most two because $k$ is unramified there, so all local Dirichlet characters on units factor modulo eight. Consequently $l$ splits in the product extension. It also splits in $E$, contradicting the nonsquare residue of $a$. This proves the lemma.

| $N$ | $[k:\mathbb Q]$ | $p$ | $h$ | $A$ | $B$ | $\sqrt p\bmod l$ |
|---:|---:|---:|---:|---:|---:|---:|
|145|8|5|29|7|2|332|
|205|16|5|41|11|4|2084|
|221|32|13|17|15|4|437|
|435|16|5|29|7|2|1150|
|445|16|5|89|13|4|2922|

The square roots lie in $K$ by the quadratic subfield formula, hence in $k$ by odd degree. The program checks the degree and computes the 2-rank from the number of squares in the real residue group, unchanged by an odd quotient. It verifies the residue tests by Euler's criterion. No class-number calculation is used.

## 4. The cyclic row at 183

Now $G$ is cyclic of order twelve by the Chinese remainder theorem. Let $F$ be its cubic subfield. If the square classes in §3 were nontrivial, the same orbit count gives a nonzero class fixed by $\operatorname{Gal}(k/F)$ of order four. Its quadratic extension $E/k$ is Galois over $F$, and abelian there since the quotient by the central kernel is cyclic. At 61 the inertia in $E/F$ has order four and maps isomorphically onto $\operatorname{Gal}(k/F)$, since 61 is totally ramified in $k/\mathbb Q$ and $E/k$ is unramified. The fixed field of this inertia is thus a quadratic extension of $F$ unramified away from three, totally real, and split at 367.

The cubic field has discriminant $61^2$ by the conductor-discriminant formula. Its period $x=\sum_{a^{20}=1\bmod61}\zeta_{61}^a$ satisfies $x^3+x^2-20x-9=0$, an irreducible cubic by reduction modulo two. Put $z'=(x^2+5x)/3$, integral by $z'^3-12z'^2-13z'-3=0$. The Minkowski bound $6\cdot61/27<14$ suffices for class number one. Among primes up to 13 only 3 and 11 split, by the twentieth-power test. Factors above 3 are principal by $z',z'+1,-2z'-1$ of absolute norm three and distinct reductions of $z'$ at their respective primes. Factors above 11 are principal by $x+1$ and its conjugates.

Thus the classes of even valuations outside three have dimension at most six by Dirichlet's unit theorem. Consider
$$
 -1,\quad 1+4x-x^2,\quad x^2-4x-2,\quad z',\quad z'+1,\quad -2z'-1.
$$
The first three are units. The [elementary check](cubic183.py) verifies that the three sign rows and the three quadratic character rows at 367 have rank six on this list, using the roots $159,279,295$ modulo 367. Hence the listed elements are a basis and no nontrivial class satisfies both tests. This rules out the quadratic extension of $F$ and proves $W$ is square.

## 5. Descent and verification

We now have two odd orbits $I=\{\tau^j,b\tau^j:0\le j<r\}$ on which $V_i$ all have the same square class. Multiplying gives a point above $z$ on
$$
 Y^2=\left(\prod_{i\in I}\lambda_i\right)\prod_{i\in I}(z-\eta_i).
$$
Use the [two-orbit descent, §§4–6](orbits.md) with genus $g=r-1$ and the [joint sign and digit test](orbit_index.md#4-keeping-the-classes-moving-at-every-step). The center is infinity for $4\mid Q$, the value among $\pm2$ agreeing with $z$ modulo eight for even $P$, and $-c$ otherwise. These centers give points by the square ratios of $2-\eta_i$, the squares $2+\eta_i$ and the chosen twists. Both candidate and center are fixed by $\tau$ because it has odd order.

Two checks ensure those descent hypotheses apply here.

* A trace difference for distinct indices $i,j$ can vanish at an odd place over $v$ only if $v\mid N$ and $i\equiv\pm j\pmod{N/v}$. For every possible collision the script verifies $\tau\equiv\pm v^t\pmod{N/v}$ for some $t$. Thus $\tau$ fixes every such place. Any nonunit twist is supported above $q$, where the same fixed-place condition holds. Consequently all Kummer coordinates of a fixed class have even valuations. This follows from their being moving at fixed places and from root separation elsewhere.
* For the $2g+1$ finite roots of the odd model the matrix encoding digits and forbidden real signs has rank $(2g+1)(d-d/r)$ in every test. Thus zero digits imply global divisibility by two for fixed classes, using only the $\tau$ unit test. The second orbit calculation is never required for subsequent halves.

For $h_2$ places above two the program checks $2gh_2$ independent local torsion columns modulo this global image and $h_2-1$ new center columns modulo both. These exclude mixed choices of signs in the deep case. The tangent columns attain rank $gd-2gh_2$ by explicit witnesses, with the upper bound from the [local argument](local-audit.md). The test direction fails in all applicable rows. In the output, 'AS' means that the binary quadratic has no solution, 'local' means that the direction lies outside the tangent span and 'matrix' means that no compatible global half exists. At the even-$P$ center depth two is impossible. This excludes failure at both bases. The [sampling argument](index-reduction.md) gives all exponents in the claim.

Run with Python 3.10 or later from this directory.

```bash
python3 twelve.py
python3 cubic183.py
```

See [the output](twelve.txt). Passing one or more supports as arguments to [twelve.py](twelve.py) restricts the calculation, for example `python3 twelve.py 145 183`. The code extends the relative index implementation and shares its descent logic. A [second implementation](audit-twelve.md) checks all 48 curves. The [separate splitting check](audit_bridges.py) tests all six splitting primes by encoding the quadratic character of each shifted numerator in a bitset. It removes a parameter whenever two members of the same orbit have opposite nonzero characters, then verifies agreement across all orbits for every survivor. It also tests both reductions of each radical. Run `python3 audit_bridges.py`. See the [general criterion](central-rank.md) for the commutator argument in higher rank. The group argument, arithmetic, and underlying geometric descent need external review and have no end-to-end Lean certification. The twelve examples do not establish a general squarefree result.

For the class field theory inputs see Washington, *Introduction to Cyclotomic Fields*, Chapters 1–4, and Neukirch, *Algebraic Number Theory*, Chapters I and VI. The method uses the classical dihedral radical behind Rédei extensions. We only need its commutator and permit ramification at two for that auxiliary extension. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, writing and calculations.
