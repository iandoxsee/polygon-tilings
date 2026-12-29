# Reflect the two slopes at mixed even indices

**Computer-assisted proof draft.** Suppose $P,Q$ are coprime nonzero integers, $Q\equiv2\pmod4$ and $U_0=0,\ U_1=1,\ U_{i+2}=PU_{i+1}-QU_i$. Let $\Delta=P^2-4Q$ and let $\alpha,\beta$ be the characteristic roots. A witness at $n$ is a prime outside $\Delta$ first dividing the sequence there and occurring to odd valuation.

Take $4\mid n$, and write
$$
 n=2ms,\qquad m=\prod_{\substack{p\mid n\\p\text{ odd prime}}}p.
$$
Here $m$ is the product of the distinct odd primes of $n$ and $s$ is even.

**Claim.** Every $n>30$ with $4\mid n$ and $m\le10000$ has a witness. There is no upper bound on the coefficients, exponents or index. For instance every $2^b3^a5^c$ with $b\ge2$, $a,c\ge0$ and product above 30 works.

[Granville, Theorem 3](https://arxiv.org/abs/1212.6306) already covers real roots. The cases of at most one odd prime follow from [the prime and power-of-two synthesis](binary-prime.md). Assume henceforth that $m$ has at least two primes. We first exclude both signs of a square for the homogeneous cyclotomic factor $C_n=\Phi_n(\alpha,\beta)$. Section 6 excludes the remaining possibility of a prime from the index times a signed square.

The [squareful argument](squareful.md#5-the-other-powers-of-two) treats $m\mid s$ at every size. For $s=2$ the [stride-two argument](four-complex.md) supplies a witness, which excludes both signs of a square by the order calculation below. We concentrate on $m\nmid s$ and $s\ge4$. Here the beginning of each set of crossings may land in the middle of a block. Pairing two inverse slopes makes their contributions from that end agree. This turns the misalignment into a symmetry that the required arithmetic parities violate.

![At index 180 two slopes require the same real parity and opposite arithmetic parities.](mixed-reflection.svg)

## 1. Two tests on the radical

Call a residue a unit if it is prime to $2m$. For an integer $T$ let $C(T)$ count positive units through $T$. For a unit $x$ put
$$
 R(x)=C(2t)\bmod2,\qquad t=x^{-1}\bmod 2m.
$$
This function is even, by reflection and the even number of units in $[1,4m]$. We need the following checks.

1. For the units in $[1,2m)$, no nonempty proper prefix $I$ of even length satisfies
$$
 \sum_{j\in I}\lfloor rj/(4m)\rfloor=0\pmod2
$$
for every positive odd $r$ coprime to $m$.
2. For the given $s$ there are units $x,y$ with $x+y\equiv s\bmod 2m$ and $R(x)\ne R(y)$.

These are sufficient conditions at any size. The [certificate](audit_mixed_reflection.cpp) proves them for all 2,827 odd squarefree composite $m\le10000$, covering **all** mixed odd multiplicities ($1<\gcd(m,s)<m$) at once. For the first test it visits rows in a shuffled order for speed and asserts that no candidate survives. For the second it marks every difference between a unit with bit one and a unit with bit zero. Negation preserves the bit, so this also marks sums. It checks all residues $s/2\bmod m$ with $1<\gcd(s/2,m)<m$. It also checks the remaining nonzero shifts with $\gcd(s/2,m)=1$ except for possible omissions at $m=15,21,39,57$, which §4 handles. An unrestricted proof of the first test and a general proof of the second for multiple singleton primes would remove the bound on $m$.

## 2. Where the prefix ends

Suppose $C_n=\pm z^2$. By the order calculation in the [squareful draft](squareful.md#1-two-scales-of-one-cutoff), the only possible index prime in this factor is $q$, for which the reduced root ratio has order $n/q^{v_q(n)}$ dividing $q-1$ or $q+1$. All other primes in $C_n$ are new, outside $\Delta$ and have their valuations unchanged in $U_n$. In particular a witness has odd valuation in $C_n$ itself.

Use exactly the [upper and lower comparisons](squareful.md#5-the-other-powers-of-two) at the same cutoff $0\le k<n/2$. The assumption $m\mid s$ in that argument was used to simplify the inverses and align crossings. Neither simplification is needed to obtain the comparisons. In detail the negative signs of $P^2-2Q-Q(\zeta_n+\zeta_n^{-1})$ are a prefix of the unit positions below $n/2$. Its valuations are even since a norm divisor prescribes a unique place of degree one. The reference $5-2(\zeta_n+\zeta_n^{-1})$ has the same reduction modulo four. Its relative norm to the real field of conductor $4m$ or $2m$ is 1 modulo four since the trace of the root sum vanishes upon removing one copy of a repeated prime, odd if available and otherwise two, still leaving a multiple of $4m$. Thus for every positive odd $r$ prime to $n$, modulo two,
$$
 F(r):=\sum_{1\le j\le k}'\lfloor rj/n\rfloor
 =\sum_{w\mid m}[1/4<\{w r^{-1}/n\}<3/4], \tag{1}
$$
$$
 \sum_{1\le j\le k}'(\lfloor rj/v\rfloor+\lfloor j/v\rfloor)=0
 \qquad(v=2m,4m). \tag{2}
$$
Primes on sums indicate restriction to unit positions. Braces denote fractional part and $r^{-1}$ is taken modulo $n$. Here $s\ge4$ ensures the smallest Mersenne exponent $n/(2m)$ in the upper reference is at least four. The lower comparison against the constant unit $-1$ also gives even total count.

The bit in (2) is periodic modulo $v$ and even under negation. At $v=4m$ remove complete blocks, whose contributions cancel in opposite pairs, and reflect the last block if needed. This gives a prefix of unit positions through $2m$ of even length satisfying the first test's equations. Thus the prefix is empty or full, and we can place $k$ exactly at a multiple of $2m$, allowing $n/2$ as the endpoint of a full list. This moves no unit across the cutoff.

## 3. Why the slopes disagree

Choose $x,y$ by test 2. Take positive $a,b$ satisfying $a=-x^{-1}$ and $b=-y^{-1}$ modulo $2m$. The two odd numbers
$$
 r=1+as,\qquad r'=1+bs
$$
are inverse modulo $n$, since $a+b+abs\equiv0\bmod2m$. By (1) the required bits are $R(y)$ and $R(x)$, respectively. To verify this, substitute $r'$ on the right for the inverse of $r$. The fractional part of $bw/(2m)$ is on a grid of denominator $2v$ for $v=m/w$ odd, hence at least $1/(4v)$ from a quarter boundary. Adding $w/n=1/(2vs)$ does not change the bit. By symmetry replace $b$ by $t=y^{-1}\bmod2m$. Now
$$
 [1/4<\{t/(2v)\}<3/4]
 =\lfloor t/v+1/2\rfloor\bmod2.
$$
The floor counts odd multiples of $v$ through $2t$. Summing over $v\mid m$ leaves precisely $C(2t)$ modulo two by inclusion-exclusion.

On the real side $F(r)=F(r')$. Indeed the base floors $\lfloor aj/(2m)\rfloor$ and $\lfloor bj/(2m)\rfloor$ have equal sums by (2). For $r$, adding $j/n$ to $aj/(2m)$ increases the floor precisely when
$$
 j\ge us,\qquad j\equiv ux\bmod 2m
$$
for some $1\le u\le k/s\le m$. This follows by taking $u$ to be the positive distance from $aj$ to the next multiple of $2m$. Only unit values of $u$ contribute. The test for $r'$ replaces $x$ by $y$. For each such $u$, the end $k$ is a block boundary. The counts lost at the start are equal because
$$
 (ux\bmod 2m)+(uy\bmod 2m)\equiv us\bmod2m .
$$
Indeed the two positive residues are either both below $us\bmod2m$ or both above it. Thus the same number of terms are lost. This contradicts the two required bits.

For example at $n=180$, $m=15$, $s=6$, take $x=13,y=23$. The slopes 139 and 79 are inverse modulo 180. The counts $C(14)=4$, $C(34)=9$ require opposite parities.

## 4. Handling the four small radicals

If $\gcd(s,m)=1$, then $s$ is a power of two. For the four radicals at the end of §1 put $B=2s$. At $B\ge16m$ use the [large-power-of-two result](binary-support.md). For $8\le B<16m$ the same certificate checks (1) directly with $n=Bm$ at every multiple of $2m$ through $n/2$, by §2. It tries odd units $r<n$ until no candidate remains. This covers all the exceptions to the difference check. At the lower end, $B=4$ was treated separately at the outset.

## 5. The second test when just one odd prime occurs once

Here $m=hq_0$ with $q_0$ prime, $\gcd(s,m)=h>1$. The prime $q_0$ need not be the largest. We prove test 2 without any bound on $m$.

Otherwise $R(x)=R(x-s)$ whenever both are units, by evenness. On the $q_0$ lifts of a fixed unit class modulo $2h$, translation by $s$ forms one cycle. Removing its one nonunit leaves a connected path. Hence $R$ is constant on the remaining lifts. Inversion permutes the fibers, so $C(2t)$ also has constant parity there.

Suppose $q_0\ge5$. Take $t\equiv-1\bmod 2h$. The difference $C(2t+4)-C(2t)$ counts the unit positions among $2t+1$ and $2t+3$, both prime to $h$. Vary $t$ modulo $q_0$ excluding $0,-2$ so that $t,t+2$ remain units. Both roots of $(2t+1)(2t+3)$ are still available, as is a nonroot. The difference therefore changes parity, impossible. Counts can be taken on arbitrary positive representatives since complete periods have even weight.

For $q_0=3$ let $\epsilon=\pm1$ with $h\equiv\epsilon\bmod3$. Take $t=2h-\epsilon$. This is a unit congruent to $\pm1\bmod 2h$. Its count should have the same parity as $C(2)=1$. But $4h-\epsilon$ is divisible by three, so $C(2t)=C(4h)$, even by the following argument. Reflect in the period $6h$ to get the same parity at $2h$. Of the $\varphi(h)$ odd integers prime to $h$ through $2h$, remove multiples of three. Their number is even by inclusion-exclusion, since for every $d\mid h$ the number of odd integers through $2(h/d)/3$ is even (write $h/d=6j\pm1$). This gives the contradiction.

## 6. The last possible old prime

Suppose there is no witness. For $s=2$ the [stride-two argument](four-complex.md) already gives a contradiction. For $s\ge4$, by the exclusion of both signs of a square and the order calculation in §2, we must have
$$
 C_n=\pm q z^2,\qquad q=\max\{p:p\mid n,\ p\text{ prime}\}.
$$
Put $h=m/q$. We have $4h\mid q-1$ or $4h\mid q+1$ since $4h$ divides the reduced order at $q$. Also $q\equiv\pm1\bmod8$. Indeed $C_n=\Phi_{2m}(\alpha^s,\beta^s)$ as all primes of $s$ divide $2m$. At two the two roots are distinct modulo two and lift to an odd and an even root. The even root raised to $s$ vanishes modulo eight, and the odd root occurs with even exponent, so $C_n\equiv1\bmod8$.

This time project the comparison to the real field of conductor $q$. The same prefix reasoning as in §2 gives, for every positive odd $r$ prime to $q$,
$$
 \sum_{1\le j\le k}'\big(\lfloor rj/q\rfloor+\lfloor j/q\rfloor\big)
 \equiv\sum_{i=1}^{(q-1)/2}\lfloor ri/q\rfloor\pmod2 . \tag{3}
$$
Here the prime on the left still restricts to $(j,2m)=1$. To see (3), removing one copy of two leaves a multiple of $q$ and the trace vanishes, so the reference norm is one modulo four. The only odd valuation occurs above $q$, at a degree-one place. The unit $E_r(\zeta_q)$ reduces there to $r$ since $\zeta_q$ reduces to one. Its finite sign is the Legendre symbol of $r$ modulo $q$, whose bit equals the right side by Eisenstein's lemma. This is the [lower sign argument](windows.md#1-what-a-missing-witness-would-imply) with a surviving prime. In particular $r$ need not be prime to $h$.

Reduce $k$ to $[0,m]$ by period $2m$ and reflection, since the left summand with its unit filter is even under negation and the middle position is a nonunit. The certificate loops over prime $5\le q\le10000/3$ and odd $3\le h<q$ with $hq\le10000$, imposing the congruences above. This gives 204 pairs, allowing even some nonsquarefree $h$ as a harmless enlargement. For each pair it starts with every $0\le k\le m$ and tests the odd $r<2q$ other than $q$ until no candidate remains. There is no surviving cutoff. This finishes the proof.


## The part checked in Lean

[MixedReflection.lean](MixedReflection.lean) checks the reflection in §3 starting with the integer floor sums. Write
$$
 S(d,k,a,v)=\sum_{0\le j\le k,\ (j,d)=1}\lfloor aj/v\rfloor.
$$
For $d,s>0$, $k<ds$, $d\mid k$, and units $a,b,x,y$ modulo $d$ with $ax=by=-1$ and $x+y=s$ modulo $d$, the theorem **inverse_floors** proves
$$
 S(d,k,1+as,ds)-S(d,k,a,d)=S(d,k,1+bs,ds)-S(d,k,b,d).
$$
Lean writes this with the subtractions moved across the equality. The proof splits each floor at its possible crossing and reflects the resulting residue class in its closed interval. Put $d=2m$ to recover the exact equality of the corrections. The equality of the base sums modulo two still uses (2). Neither that arithmetic input nor the finite certificates are formalized here.

## Reproduction and limits

~~~sh
g++ -O3 -std=c++17 audit_mixed_reflection.cpp -o /tmp/mixed-reflection
/tmp/mixed-reflection
bash verify_mixed_reflection.sh | diff - mixed-reflection-lean.txt
~~~

The certificate is part of this paper proof. It checks the two tests on the radical, the four exceptional radicals and the returning primes. The arithmetic comparison relies on earlier drafts. There is no end-to-end Lean verification or claim of priority. For [Granville's question, §7](https://arxiv.org/abs/1212.6306) the bound on the radical and the restriction on the powers of two would also have to be addressed.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, code and checks.
