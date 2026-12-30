# Moving the sign reference at three times a prime

**Proof draft for review.** Let $q\ge7$ be prime and $N=3q$. Take coprime odd integers $P,Q$ with distinct characteristic roots of nontorsion ratio, and $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Use $n=N$ or $2N$ with $n>30$ and $s=1$ or $-1$, respectively. Write
$$
 z=s(P^2/Q-2),\qquad c=\pm1,\qquad c\equiv sQ\pmod4 .
$$
Index the conjugates $\eta_j=2\cos(2\pi j/N)$ by $J=\{1\le j<N/2:\gcd(j,N)=1\}$. Let $T$ be the largest index with $\eta_j>z$, or zero if there is none. A witness first divides the sequence at $n$ to odd order and lies outside $P^2-4Q$.

**Claim.** If there is no witness, the prefix through $T$ equals the prefix through the reference cutoff in each of these ranges.

| Twist | Reference | Range |
|---|---:|---:|
| $c=1$ | $q$ | $T\le 7q/5$ |
| $c=-1$ | $q/2$ | $T\le3q/4$, or $T\le q$ when $q\not\equiv23\pmod{24}$ |

In particular, $z\ge-2\cos(\pi/15)$ suffices for the first range, and $z\ge0$ suffices for the second. This is a necessary angular condition. It does not eliminate the interval immediately around either reference. For example with nonreal roots, a fixed $z$ strictly inside the indicated range and different from $-c$ eventually lies outside the reference interval as $q$ grows. There is no class-number or signature-rank hypothesis.

![The shifted sign reference and the range where any other prefix is impossible](shifted3.svg)

## 1. The shifted equations

Let $I$ be the symmetric difference of the two prefixes and put $B_a(x)=|ax|_N\bmod2$ using least absolute residues. With $\chi$ the nonsquare bit modulo $q$, failure implies for some bit $E$ that
$$
 \sum_{x\in I}B_a(x)=
 \begin{cases}
 E\chi(-1),&3\nmid a,\\
 E\chi(2),&3\mid a,
 \end{cases}
 \qquad N\nmid a . \tag{1}
$$

Indeed apply the [three-times-prime argument](edge3.md) to
$$
 W=(P^2-2Q-sQ\eta_1)/(1+c\eta_1).
$$
Here $W\equiv-1\bmod4$ by oddness of both coefficients. The denominator is a unit outside $q$, by factoring $1\pm X+X^2$ at a primitive $N$th root. Thus at failure all valuations of $W$ are even except possibly at the unique place above $q$ with parity $E$. The signs of $-W$ give $I$ up to complementation. Pairing with $\eta_{a/2}$ gives (1) just as before. All masks have even weight on $J$ by the argument there. For $3\mid a$ and $q\nmid a$, the folded residues modulo $q$ occur twice. The masks with $q\mid a$ and $3\nmid a$ are constant one, so the length parity is $E\chi(-1)$.

On a list lying below $q$ we have $B_{1/2}+B_{3/2}=B_1$, hence $E\chi(2)=0$. For a list lying above $q$, replace each $j$ by $x=N-2j$ to reach the same conclusion, since (1) is invariant under multiplication of the list by any unit modulo $N$. Thus in either situation, if the list has odd length one can **append the virtual index $q$**. Its mask is one for $3\nmid a$ and zero otherwise, so the new list has even length and every mask sum is zero. For even length this is already true. We will append only at the reference $q$.

We use two elementary facts. First, for $3\mid a$ we have $B_{3u}(x)=|ux|_q\bmod2$, so every nonzero multiplier modulo $q$ is available on the projected list, including fractions with denominator coprime to $q$. One can replace $x$ by $q\pm x$ in those tests. Second, given an odd modulus $M$, an even $D$ coprime to $M$, a positive integer $h$ and $w M\equiv h\pmod{2D}$, we have
$$
 |(h/D)x|_M\equiv \left\lfloor\frac{wx+D/2-1}{D}\right\rfloor\pmod2
 \quad (0<hx\le M). \tag{2}
$$
The integer $(hx-wMx)/D$ is an even representative. The nearest multiple of $M$ to subtract gives the floor with $1$ replaced by $hx/M$. This proves (2), also valid at $x=0$.

## 2. Complete pairs below q

For a nonempty even list write its size as $2b$ and let $B=2^{v_2(b)}$. On any $b$ consecutive pairs $(3i+1,3i+2)$, $B_1$ has odd sum if $b$ is odd. Otherwise use (2) with $M=N,h=1,D=B$. The two progressions each visit all residues in a block of $B$ pairs. Subtracting the residues from the numerators gives floor sum $3wB-1$ on the initial block. Translating its starting index by any integer adds an even sum. The odd number of blocks gives a contradiction.

For reference $q/2$, the cut is between such pairs since $q\equiv1,5\bmod6$. If the length is odd then $q\equiv7\bmod8$ since $E\chi(-1)=1$ and $E\chi(2)=0$. The sum of $B_2$ must be one, so $T>3q/4$. If $q\equiv7\bmod24$, the first retained entry above $q/2$ is $(q+1)/2$, which is even. A list of $b$ pairs followed by the next first entry then has even $B_1$ sum, since the pairs contribute $b$ modulo two and so does the last entry. This proves the second row.

## 3. The reference q from both sides

Append the virtual entry if needed and suppose the resulting nonempty list has $2b$ entries, with $B=2^{v_2(b)}$ as before. A useful block calculation works modulo $q$. For $d=3$ or $6$ and $D=dB$ even, let $w$ be coprime to $D$. On the pairs $(di+r,di+s)$ with $i$ ranging over any $b$ consecutive integers, sum the floor in (2). Each progression gives a complete residue system after dividing the step by $d$. The total modulo two is
$$
 \left\lfloor\frac{wr+D/2-1}{d}\right\rfloor+
 \left\lfloor\frac{ws+D/2-1}{d}\right\rfloor . \tag{3}
$$
Indeed for the block starting at zero, the first progression contributes $(w-1)(B-1)/2$ plus the first floor, and the same offset occurs on the second. Translating the starting position by $u$ adds $2wu$ on a block of $B$ pairs.

**Approaching from below.** If the list ends in residue two modulo three it consists of the complete pairs already excluded in §2. Otherwise it ends in residue one. Write $k=q-j$. If $q\equiv2\bmod3$, the pairs of $k$ are $(3i+1,3i+3)$, and if $q\equiv1\bmod3$, the pairs are $(3i,3i+2)$, in both cases for $0\le i<b$. If $b$ is odd use (2) modulo $q$ with $D=2,h=1$. Entries differing by two give opposite bits. Otherwise take $D=3B,h=1$. Formula (3) is odd in both cases. Indeed $w\equiv5\bmod6$ for $(r,s)=(1,3)$ and $w\equiv1\bmod6$ for $(0,2)$. This contradicts zero mask sums.

**Approaching from above.** Put $x=3q-2j$ and arrange the augmented list in increasing order. It consists of consecutive odd positive integers coprime to three, up to a maximum at most $q$. If the final entry is one modulo six, the pairs have the form $(6i-1,6i+1)$. For odd $b$ use the denominator-two test modulo $q$ just given on these pairs. For even $b$ take $D=6B,h=1$. Formula (3) is odd since $6\nmid w$ and the two offsets are opposite.

It remains to consider a list ending in residue five. Set $k=j-q$, so $0\le k\le2q/5$ under the first row's hypothesis. There are two possibilities:
* For $q\equiv1\bmod6$ the virtual entry is absent and the pairs are $(3i+1,3i+3)$.
* For $q\equiv5\bmod6$ it is present and the pairs are $(3i,3i+2)$.

Again $i=0,\ldots,b-1$. Odd $b$ is excluded by denominator two. For even $b$ we need the opposite residue of $w$ from the test with $h=1$. Use $h=5$ and $D=3B$, with $wq\equiv5\bmod 2D$. Then (3) is odd as in the lower case.

Here $5k$ may exceed $q$. To check (2), return to the exact floor with $5k/q$ in place of one. Since $5k/q\le2$, the result can differ only when $wk+D/2\equiv1\pmod D$. Reducing modulo three gives $k\equiv-q\bmod3$. Those are exactly the omitted entries, since $q+k$ would be divisible by three. Thus the computed parity is valid, completing the proof.

The last calculation gives a necessary condition beyond the stated range as well. If the shifted interval at $q$ survives, then it comes from above, has the final orientation in $x$, and has even $b$. At least one retained $k>2q/5$ must satisfy $5k\equiv2q+D/2\bmod D$. We have not excluded that possibility.

The [finite check](audit_shifted3.py) tests (1) directly at all the stated cutoffs for the sampled primes. This is a proof draft requiring independent review, without Lean certification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs and checks.

## 4. A further restriction on the second reference

In the remaining case of §2 with $3q/4<T\le q$, $q\equiv23\bmod24$, failure forces $v_2(q+1)$ to be **even and at least four**. In particular the extension in the second row also works unless $q\equiv-1\bmod48$.

Write $q=6U-1$ with $4\mid U$. The odd-size interval consists of the pairs $3i+1,3i+2$ for $U\le i<U+X$ with the last term $3(U+X)-1$ deleted. Here $X>0$. For any power of two $D\ge2$, apply (2) with $h=1$ to this list at both moduli $q$ and $3q$. Denote the two sums by $f_q(D),f_{3q}(D)$. Equation (1) requires zero and one, respectively.

Let $A=2^{v_2(U)}$, $B=2^{v_2(X)}$. If $A\le B$, use $D=A$. The complete pairs give $X/A\bmod2$ at modulus $q$ by the block calculation in §2. Since $q\equiv-1\bmod 2A$, take $w=-1$ in (2). The deleted term then contributes $(U+X)/A\bmod2$. This gives $f_q(A)=1$, impossible.

Thus $B<A$. Take $D=2B$. Translating the starting index $U$ to zero adds $U/D$ modulo two to each sum, since the list has odd size. Increasing $X$ by $D$ adds nothing overall. Indeed the extra block of complete pairs contributes one, and the two deleted positions differ by $3D$, changing the deleted bit by one. Hence evaluate at $X=B$, $U=0$, before adding $U/D$. We still have $q\equiv-1\bmod 2D$.

At modulus $3q$, take $w=(4B-1)/3$ for $B\equiv1\bmod3$ and $w=(-4B-1)/3$ otherwise. The resulting sum is zero. For $B=1$ this is the single entry one with $w=1$. Otherwise the numerators for each progression reduce modulo $2D$ to the $B$ consecutive values starting at $w$ or $2w$, because $3w\equiv-1\bmod 2D$. Omit $2w$ itself, representing the deleted position. If $w>0$, the first progression contributes $w-B=(B-1)/3$ ones, an odd number. The second contributes $B-1$ ones. If $w<0$, the first gives $B$ ones and the second gives $3B+2w=(B-2)/3$ ones, both even. Thus $U/D$ must be odd, ruling out $B=1$ since $4\mid U$.

At modulus $q$ use $w=-1$. Before adding $U/D$ the ones are precisely the nonmultiples of three from $B$ through $3B-2$. Their number is $B-1+\lceil B/3\rceil$. This must be odd, forcing $B\equiv1\bmod3$. As $B$ is a power of two at least two, $v_2(B)$ is positive and even. Finally $v_2(q+1)=v_2(B)+2$ by oddness of $U/(2B)$, as claimed.
