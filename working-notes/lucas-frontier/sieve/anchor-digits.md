# The two anchor tests need only the primes themselves

**Proof draft with a finite computation.** Keep the hypotheses and conclusions of [recovering a third or sixth](anchored-powers.md), including the optional relaxation at the end of §4. In particular $P,Q$ are odd and coprime, $P^2<4Q$, the root ratio is nontorsion and $q\not\equiv\pm1\bmod p$. Make the following changes to the signature hypotheses.

* At $q$, apply either original test at **$q$ alone** if $q>5p/2$. For the optional size relaxation with $q\le5p/2$, retain the original test at $q^b$.
* At each prime whose exponent exceeds one, use the digit test below. It passes automatically for every prime from 7 through 20000 by the attached calculation. Alternatively keep the original test at that prime power.

In particular if $7\le p<q\le20000$, $q>\max(73,6p)$ and the two stated residue and signature conditions hold, the conclusion at $N=p^a q^b$ and $2N$ holds whenever $N>4\pi Q$, **without a signature test at $p$**. Under the additional doubling hypotheses of [§5](anchored-powers.md#5-lifting-the-sign-choice-through-powers-of-two), the conclusion at $2^cN$, $c\ge2$, still holds for $2^cN>24\pi Q$.

**An example with unbounded exponents.** Take $p=29$ and $q=199$. The larger prime is $25\bmod29$, exceeds $6p$, and $2^{15}=-1\bmod99$. Also $29$ has order 99 modulo 199 since its powers at exponents $99,33,9$ give $1,92,103$. Its powers and their negatives exhaust the nonzero residues. Thus for these coefficients every $n=2^c29^a199^b>24\pi Q$ with $a,b\ge1$ and $c\ge0$ has a witness. In particular the first sign test at $199$ suffices even though it fails at every $199^b$ with $b\ge2$, since $2^{99}=1\bmod199$.

The lower projection determines all but the last digit of a lift. Two tests measure that digit by rounding down and rounding to the nearest integer. Together they also determine which way the previous digits were reflected.

![Rounding distinguishes two lifts](anchor-digits.svg)

## 1. The starting point

Write $d=3,6$ for the reference denominator, $K$ for the original cutoff and $R=\lfloor N/d\rfloor$. At each level $m\mid N$ with radical $pq$ let $K_m$ denote the fold of $K$ modulo $m$ into the lower half by $u\mapsto m-1-u$. Write $R_m=\lfloor m/d\rfloor$, the fold of $R$ since $N/m\equiv\pm1\bmod d$.

Under failure, the difference of these two prefixes on unit pairs at $m$ is orthogonal to all sine signatures. Indeed norm down as in [§1](anchored-powers.md#1-from-a-missing-witness-to-equal-sets), where complements are harmless since the full sine weight is even for two odd prime factors, by [the permutation sign argument](zero-lifts.md#1-the-sign-law).

First suppose $q>5p/2$. Then $K_{pq}=R_{pq}$. Apply [the moments at $q$](anchored-powers.md#2-the-first-digit-at-q) and the reflection calculation of §4 there with $q$ in place of $q^b$. This gives $K\equiv R$ or $-1-R$ modulo $pq$, enough for folded equality. Thus this starting argument needs $q>5p/2$, in addition to the two exclusions $p\not\equiv\pm2^{\pm1},\pm5^{\pm1}\bmod q$ and $q>73$. When $q\le5p/2$, retain the original test at $q^b$ and begin at $p q^b$ instead.

An original test at $p^a$ allows starting at $p^a q$ instead of $pq$: the folds at $p$ are already determined by the base calculation and (1) of the previous draft, so its §3 gives the fold of $K$ at $p^a$. Both orientations agree modulo $p$ by its §4. Likewise the original test at $q^b$ gives the start at $pq^b$. If both tests are retained simply use that draft.

## 2. One lift

Suppose $m=lW$, where $l$ is either prime and $W$ still contains both primes. Denote the other prime by $r$. Assume $K_W=R_W$. Set
$$
 h=(l-1)/2,\quad s=\lfloor l/d\rfloor,\quad t=\lfloor l/(9-d)\rfloor,
 \qquad D=\lfloor K_m/W\rfloor,\quad B=h-\lfloor K_m/W+1/2\rfloor.
$$
The reference gives $(D,B)=(s,t)$ by direct rounding. We have $B=h-D$ or $h-D-1$. The remainder of $K_m$ modulo $W$ is that of $R_m$ or its reflection. These remainders lie strictly on opposite sides of $W/2$ since $W>6$. Thus orientation $e=1$ (same remainder) occurs exactly for $D+B=s+t$; otherwise put $e=-1$.

For nonzero residues modulo $l$ let
$$
 A(y)=[y\le u]+[y/r\le v],\quad
 C(y)=[y\le h]+[y/r\le h],
$$
taking least residues, $u=R_m\bmod l$, $v=\lfloor R_m/r\rfloor\bmod l$. Each of $u,v$ is $s$ or $l-1-s$. All counts are modulo two. Up to constants $A(y)$ counts units through $R_m$ of residue $y$, by deleting multiples of $r$. Complete blocks of $W$ contribute evenly. Thus the analogous count through $K_m$ is $A(ey)$ up to constants by reflecting $j\mapsto W-j$. The analogous half-block count is $C(y)$ up to constants, and $C$ is even under negation.

The following two functions must be constant for nonzero $x$:
$$
 \sum_{i=1}^D A(eix)+\sum_{i=1}^s A(ix),
 \qquad
 \sum_{i=B+1}^h(A(eix)+C(ix))+\sum_{i=t+1}^h(A(ix)+C(ix)).
$$
Indeed take $a$ positive even with $x=-1/a\bmod l$. Use the slopes $1+aW$ and $2(1+aW)+m$ as in [the prime-power calculation](lifted-digits.md#2-two-tests-for-the-first-digit). The base floors $\lfloor aj/l\rfloor$ have fixed total parity on the difference of prefixes because counts of opposite residues agree modulo two and the lift is even. The first crossings start at $iW$, selecting residue $ix$. In the sum of the two tests, the base floors for $2a$ also have fixed parity, adding $m$ costs a fixed term and even heights cancel. The remaining crossings start at $(2i-1)W/2$, contributing the half-block correction at residue $(2i-1)x/2$. These indices up to sign are the last $h-B$ or $h-t$ pairs, so replacing $x$ by $-x$ gives the second expression.

## 3. A test independent of the exponent

Put $H_j(x)=\sum_{i=1}^j[|ix|_l\le s]$ on the opposite pairs, where $|\cdot|_l$ is the magnitude of the least absolute residue. Adding each test at $x$ and $-x$ shows
$$
                    H_D+H_s,\qquad H_B+H_t
$$
are both invariant under multiplication by $r$. Indeed $A(y)+A(-y)=[|y|_l\le s]+[|y/r|_l\le s]$ and $C$ cancels. Since $r\ne\pm1\bmod l$, its action generates a nontrivial subgroup.

**Digit test.** For each $d$ and pair $0\le D,B\le h$ with $D+B=h$ or $h-1$, excluding $(s,t)$, test the two invariances. If both hold, test the two original constancies for each of the four choices $u,v\in\{s,l-1-s\}$. The test passes if no pair survives. A pass gives $D=s,B=t$ and $e=1$, so $K_m=R_m$. Induction proves $K_N=R_N$ and the size bound and lifting at two follow unchanged.

The [finite check](audit_anchor_digits.py) first allows every nontrivial subgroup. It suffices to check the prime-order subgroups of the cyclic group of order $h$, since every nontrivial subgroup contains one. Writing $g$ for a primitive root, encode $[|g^i|_l\le s]$ as a binary integer with bit index $i$. Adding the point $g^j$ to a prefix toggles the word rotated right by $j$. A subgroup of prime order $k$ acts by rotation through $h/k$. The only survivors for $7\le l\le20000$ all have $d=6$ and $k=2$:

| $l$ | $(D,B)$ |
|---|---|
| 17 | $(0,7)$ |
| 29 | $(0,14),(7,7),(9,4),(14,0)$ |
| 41 | $(0,20),(13,6),(20,0)$ |

Each surviving word has stabilizer of order **at most two** jointly with the other word, as the script verifies by testing all multipliers at those three primes. Thus only $r^2=-1\bmod l$ needs checking. Neither square root passes both original constancies for any choice of endpoints. This proves the stated finite range. At larger primes the same test applies with the actual residue of the other prime. It has no dependence on the exponents, but a proof of universal success is open.

Run `python3 audit_anchor_digits.py` with SymPy installed. Two optional integer arguments restrict the inclusive prime range. The script separately compares 3,156 pairs of crossing functions with direct floor sums.

This argument and finite check are drafts for independent review, without Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and computation.
