# Two distinct odd primes, with neither prime bounded

**Computer-assisted proof draft for independent review.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$ and $P^2<4Q$. Define $U_0=0$, $U_1=1$, $U_{i+2}=PU_{i+1}-QU_i$. A witness at $n$ is a prime away from $P^2-4Q$ that divides $U_n$ to odd order and divides no earlier positive-index term.

**Proposed theorem.** For all distinct odd primes $p<q$ with $pq>15$, there is a witness at each of $pq$ and $2pq$.

The restriction has a reason. For $P=1,Q=2$, $U_{30}=-5^2\cdot11\cdot89$. These primes already occur at 6, 10 and 15. We make no claim here at 15 itself.

**What makes an unbounded computation possible?** A missing witness forces $q$ to return from an earlier term. That puts $q$ exactly one unit from a multiple of $p$. The inverse of $p$ modulo $q$, up to sign, is then the quotient $c$ in $q=cp\pm1$. In a floor sum with multiplier $c$, dividing $q$ by $c$ leaves $p$ plus a perturbation of size $1/c$. The perturbation changes the counting rule only at multiples of $c$. Moving those boundaries by whole periods preserves all the tested parities.

![The same residue, coarse location and fine position preserve a translated prefix when the quotient changes](transport.svg)

The [second calculation](staged.md) reproduces the exclusion directly from residues. [Lean](ThresholdBands.lean) now proves the simultaneous floor-sum transfers of §§3–4. A [filtered extension](trifast.md) treats $3pq$ and $6pq$ for $3<p<q$.

## 1. The only shift that matters

Suppose one of the two indices lacks a witness. By [the elementary discriminant argument, §§1–2](sqfree.md), the largest prime $q$ occurs to odd order in the cyclotomic factor, and
$$
 q=cp+e,\qquad e=-(-1)^{(q-1)/2},\qquad c\equiv2\bmod4.
$$
Indeed $p\mid q-e$ and $q-e\equiv2\bmod4$. We only need the first two sections of that argument.

For odd $v$ and a unit $r\bmod v$, let $r_0$ be an odd representative and set
$$
 F_v(k,r)=\sum_{j=1}^k\lfloor r_0j/v\rfloor \pmod2,\qquad
 G_v(k,d;r)=F_v(k,dr)+F_v(k,d).
$$
The difference $G_v$ is unchanged on replacing $d$ by $-d$, since each floor at a negated multiplier contributes one extra bit for $0<j<v$.

The [single-prime projection](shifts.md#1-project-to-a-single-prime) now requires, for some $0\le A,B\le(q-1)/2$ and every unit $r$,
$$
 F_q(A,r)+G_q(B,c;r)
   = [2(r^{-1}\bmod q)>q]+F_q((q-1)/2,r). \tag{1}
$$
For clarity, test the unit at the conjugate indexed by $p^{-1}$. The reference trace on removing $p$ uses that same conjugate, giving exactly the inverse bit. The old prime contributes the Legendre bit because the root of unity of order $q$ reduces to 1 and the old valuation is odd. This is the full floor sum by Gauss's lemma. The real contribution starts with a common cutoff $k<pq/2$ at the top level. A suffix has the same parity as the complementary prefix since the relative degree $p-1$ is even. Removing multiples of $p$ gives $A=\lfloor k/p\rfloor$. In the unrestricted part fold $k\bmod q$ by reflection to $B=\min(k\bmod q,q-1-(k\bmod q))$. Its step is $p^{-1}\equiv-ec\bmod q$. This proves (1). We allow the two endpoints to vary independently from here on.

The projection uses the Hilbert-symbol comparison of [the earlier draft](comparison.md), with the [order argument](compression.md#arithmetic-inputs). The arithmetic inputs and the computation have not been verified end to end in Lean.

## 2. A finite set of tests

Put $L=60$ and $R=2L=120$. Take $r=-1$ and all $r=a/b$ with $a,b$ positive divisors of $L$, $\gcd(a,b)=1$, excluding $1/1$. There are 45 tests in total. Assume first $q>R$.

The right side of (1) depends only on $q\bmod R$. At $-1$ this is immediate. For a fraction put $u=-bq^{-1}\bmod a$. The inverse is $(b+uq)/a$. Since $0<2b<q$ the bit is $[2u\ge a]$. The full sum is the Legendre bit of $ab$ and only the primes 2, 3 and 5 occur. Their bits depend on $q$ modulo 8, 12 and 5 respectively.

We prove that all the tested left sides can be realized at a specified **auxiliary odd integer**, which need not be prime. The proof uses only integer floors. The variables $P,Q$ do not enter it.

## 3. Moving the translated prefix

Write $Y=B/q$. For fixed $e$ the bits $G_q(B,c;r)$ are determined by
$$
 p,\ c,\ B \pmod R,\qquad
 m=\lfloor L Y\rfloor,\qquad u=\lfloor L cY\rfloor\bmod LR. \tag{2}
$$
At $-1$ the bit is $B\bmod2$. For a fraction, including $1/1$ for the subtracted term, take $K=(b-ca)q^{-1}\bmod 2b$. Then $(ca+Kq)/b$ is an odd representative. Its floor at position $j$ is
$$
 \left\lfloor\frac{Kj+ca\,j/q}{b}\right\rfloor.
$$
The base sum with only $Kj$ depends on $B\bmod R$. Indeed shifting $j$ by $L$ adds $KL/b$ to every base floor, and $L$ is even. This also shows that any full period of $R$ terms has even sum.

For the excess over the base, count a crossing for $1\le i\le ca\,j/q$ with $Kj+i\equiv0\bmod b$. Since $(q,ca)=1$ and $j<q$, equality at the upper boundary cannot occur. Write $I=\lfloor caY\rfloor$. For each $i=1,\ldots,I$ and each $0\le y<b$ with $Ky+i\equiv0\bmod b$, the number of positions $j\equiv y\bmod b$ is
$$
 \left\lfloor\frac{B-y}{b}\right\rfloor-
 \left\lfloor\frac{ip-ay+\lfloor e i/c\rfloor}{ab}\right\rfloor. \tag{3}
$$
Indeed these are precisely the positions above $iq/(ca)$ through $B$ in this class. The inner floor is legitimate since $ip-ay$ and $ab$ are integers. Keeping the denominator unreduced permits common factors of $b$ and $c$.

**The cancellation that matters.** Freeze $v=\lfloor e i/c\rfloor$. Consider any $R$ consecutive heights. For a fixed $y$ the eligible heights form $2M$ terms of an arithmetic progression of difference $b$, where $M=L/b$. Pair its first $M$ terms with its last $M$. Each pair is separated by $L$, so the lower floor in (3) changes by exactly $pL/(ab)$, an integer since $ab\mid L$. The two upper floors are identical. Each of the $bM=L$ pairs over all classes contributes the same parity, and $L$ is even. Thus **every block of $R$ heights has even total**. This argument holds with any starting height while $v$ stays frozen.

For $e=1$ split the positive integers at $c,2c,\ldots$, putting each boundary in the new piece. For $e=-1$ put each boundary in the old piece. The number $\lfloor aY\rfloor=\lfloor am/L\rfloor$ determines how many boundaries are reached through $I$, as $I=\lfloor acY\rfloor$. An empty final piece is harmless. The endpoints of every piece are known modulo $R$ because $c$ is known modulo $R$ and
$$
 I=\left\lfloor\frac{\lfloor LcY\rfloor}{L/a}\right\rfloor
$$
is known modulo $R$ from $u$. With $v$ fixed, moving either endpoint by a multiple of $R$ costs zero by the preceding cancellation. This proves (2).

For $F_q(A,r)$ the corresponding data are simply $q,A\bmod R$ and $\lfloor LA/q\rfloor$. Use the same floor formula with step 1. There are $\lfloor aA/q\rfloor$ crossings to consider, and the lower bound at each is $iq/a$, known for the parity computation from $q\bmod 2ab$.

## 4. One representative covers a whole class

Set
$$
 C=LR+(c\bmod R),\qquad P'=LR+(p\bmod R),\qquad V=CP'+e.
$$
These integers are auxiliary. In particular $P'$ is unrelated to the Lucas coefficient $P$. The residues give $V\equiv q\bmod R$. In particular $(V,LC)=1$, since $(V,L)=1$ and $V=CP^{\prime}+e$. For any actual $B$, choose the least integer $u'\ge mC$ congruent to $u\bmod LR$. Then $u'<(m+1)C$ since $C\ge LR$. Choose $B'\equiv B\bmod R$ with
$$
 \frac{Vu'}{LC}<B'<\frac{V(u'+1)}{LC}.
$$
The interval has length $V/(LC)>R$ since $P'\ge LR+1$. It lies in the lower half and ensures $\lfloor LB'/V\rfloor=m$ and $\lfloor LCB'/V\rfloor=u'$. Thus (2) gives the same bits. Similarly choose $A'$ in the required coarse cell with its prescribed residue modulo $R$.

This proves the direction needed for exclusion. Every collision at the original primes would appear among the auxiliary prefixes. Extra possibilities in the auxiliary problem do not affect the proof.

## 5. Exhaustion and independent checks

[The verifier](transport.cpp) uses $e=\pm1$, $c=2,6,\ldots,118$ and all odd $p=1,3,\ldots,119$ as residues. Keep $(cp+e,60)=1$. This includes the small primes 3 and 5 as possible $p$. For each of the **2,352 classes**, it stores all first-prefix words and looks for a second-prefix word whose sum with one of them equals the prescribed target. **No class has a match.** [Output](transport.txt).

Here is how the program enumerates every prefix at $V$ without looping separately over all 45 multipliers at every position. For step $d=1$ or $C$, in block $s=\lfloor Ldj/V\rfloor$ the summand for $a/b$ is
$$
 \left\lfloor\frac{Kj+\lfloor sa/L\rfloor}{b}\right\rfloor,\qquad K=(b-da)V^{-1}\bmod 2b.
$$
Within the block the summands have period $R$ with even total, by the same pairing at distance $L$ as before. The block ends at $\lfloor V(s+1)/(Ld)\rfloor$ since $(V,Ld)=1$ and $0<s+1<Ld$. Each block contains at least $R$ positions. The first $R$ prefix updates therefore include every word in that block, including the initial word. Carry the final prefix into the next block using the length modulo $R$. When $\lfloor sa/L\rfloor$ increases by one to $z$, exactly the positions with $Kj+z\equiv0\bmod b$ toggle. The bit for $1/1$ is added into all fraction bits. A separate bit records $-1$. The full prefix at step 1 is checked against the supplementary laws for 2, 3 and 5. The lookup filter always confirms matches by exact word equality.

[A separate program](check_transport.cpp) evaluates the translated words by crossing heights after reducing each fraction $ca/b$ to lowest terms. It keeps every endpoint residue in every cell independently. This calculation uses only $p$ modulo $R$ in the crossing terms, with $q=C(p\bmod R)+e$. The first 768 classes tested impose $(p,60)=1$ and, when $q\equiv3\bmod4$, $q\equiv3\bmod8$. They all pass. [Output](check_transport.txt). The main calculation does not use either extra restriction.

[Lean](Transport.lean) verifies the shift in the lower floor and the even total after the eligible positions for each $y$ have been written as progressions. In the file $d=L/(ab)$, $M=L/b$ and the sign of the fixed correction is included in $v$. [Axioms](transport-lean.txt). This checks the cancellation, leaving the passage to the progressions, the other reductions and the exhaustion outside Lean.

**Small primes.** For $q\le120$ use the [original sign comparison](individual.md#1-a-condition-on-one-index) at $pq$. All odd units with the same residue modulo $2p$ must give identical real plus reference bits, since the old symbol is the same. The [Python check](audit_transport.py) tries every cutoff, using this equality with the first encountered representative of each class. It tests the 40 prime pairs allowed by §1, leaving only 15. The same script uses Euclidean floor sums to compare 1,195 pairs of actual and transferred prefix vectors, including positions near boundaries and inputs far larger than the representatives. [Audit output](audit_transport.txt). These sample comparisons check the formulas, while §§3–4 prove the transport for arbitrary inputs.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -fopenmp transport.cpp -o /tmp/transport
OMP_NUM_THREADS=4 /tmp/transport | diff - transport.txt
python3 -B audit_transport.py | diff - audit_transport.txt  # requires SymPy
g++ -std=c++17 -O3 -Wall -Wextra -fopenmp check_transport.cpp -o /tmp/check-transport
OMP_NUM_THREADS=4 /tmp/check-transport | diff - check_transport.txt
cd ../../lean
lake env lean ../lucas-frontier/sieve/Transport.lean | diff - ../lucas-frontier/sieve/transport-lean.txt
~~~

The method uses the returning-prime relation $q=cp\pm1$ essentially. It bypasses the [general two-difference question](shifts.md) for this Lucas application. It leaves that abstract question and squarefree indices with three or more odd prime factors and a returning prime open in general.

Research draft on [Granville, §7](https://arxiv.org/abs/1212.6306). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, code and checks. No priority claim is made.
