# A power of two distinguishes the projected sign patterns

A wrong choice of interval in [the mixed prime-power argument, §3](mixed-binary.md#3-project-the-wrong-choice) would force a certain parity count $W$ to stay fixed under doubling. **Lean checks that this invariance is impossible** for every prime $p\ge 7$ and both cutoffs in that argument. The proof uses an explicit test for short intervals and a double count to handle the longer ones.

For a positive modulus $p$ write
$$
 J_p(y)=[p<3(y\bmod p)<2p],\qquad
 P_k(x)=\sum_{j=1}^k J_p(xj),\qquad
 O_k(x)=\sum_{1\le j\le k,\ j\ {\rm odd}} J_p(xj).
$$
Take least nonnegative residues and add bits modulo two. Fractions inside $J_p$ denote modular division.

## The checked claim

For every prime $p\ge 7$, positive integer $B$ with $3\nmid B$, $M=2pB$ and $c\in\{3,6\}$, put
$$
 W(x)=\sum_{1\le j,\ cj<M,\ j\ {\rm odd},\ p\nmid j}J_p(xj).
$$
Then **some** $0<x<p$ satisfies $W(2x)\ne W(x)$. The witness may depend on $c$. This is `even_mask_nonperiod` in [DyadicMasks.lean](DyadicMasks.lean). Its corollary `mixed_nonperiod` specializes to $M=2^{b+1}p^{a+1}$ for all $a,b\ge0$.

The distinction between the two statements matters. In the specialization, the summation positions are exactly the units modulo $M$ below $M/c$. For general $B$ we still exclude only multiples of $2$ and $p$. Additional prime factors of $B$ impose no further exclusions here. For example, when $M=70$, $p=7$, the position $5$ is included at both cutoffs. A projection with the full unit filter would require another argument.

![The test modulo 29 selects three of five positions in a lower interval. In an upper tail it changes the count from two to one.](dyadic-lean.svg)

## How the test works

**Transfer to a smaller modulus.** For odd $p$, a power of two $D$ and $3j<p$, write $Dz=j+pt$ with $z=j/D\bmod p$ and $0\le t<D$. Then
$$
 J_p(j/D)=J_D(-j/p)=:f_D(j).
$$
Indeed $3Dz/p=3t+3j/p$. The correction is smaller than one and neither $D$ nor $2D$ is divisible by three, so the comparisons with both boundaries stay the same. The advantage is that $f_D$ repeats every $D$ positions and agrees at opposite positions.

**Lower intervals.** Take $0\le u<v$ with $3v<p$. If $v-u$ is odd put $E=u+v+1$. Otherwise put $E=v-u$. In both cases take $D$ to be the largest power of two dividing $E$. In the odd case reflect the interval $(u,v]$ by $j\mapsto E-j$. In the even case periodicity first lets us use $1,\ldots,E$ instead, and the endpoint $E$ contributes zero. In either case all pairs cancel and the center $E/2$ maps to $D/2$, contributing one. Thus the parity on $(u,v]$ changes from zero at $1$ to one at $1/D$ with $D\le 2v$.

**Upper tails.** Suppose $\lfloor p/3\rfloor\le k<h=\lfloor p/2\rfloor$. Write $L=h-k$ and take the largest power of two $D$ dividing $L$. In the tail $k<j\le h$ all original bits are one. At multiplier $1/(2D)$, put $x=p-2j$. The values of $x$ are the first $L$ odd numbers in reverse order, each with $3x<p$. The new bit is $J_p(-x/(4D))=f_{4D}(x)$.

The first $D$ odd positions represent the odd residues modulo $4D$ up to sign. Multiplication by $-1/p$ permutes these pairs. Of the representatives $1,3,\ldots,2D-1$, exactly $\lfloor(4D+3)/6\rfloor$ fall below the middle third. This count is odd since $3\nmid D$. The next block of $D$ positions reflects the first, and the pattern repeats every two blocks. Since $L/D$ is odd, the tail changes parity. The full sum through $h$ is invariant under unit multiplication by the same opposite-pair symmetry, so the prefix changes too.

[Dyadic.lean](Dyadic.lean) and [DyadicUpper.lean](DyadicUpper.lean) therefore prove that for **every odd modulus** $p$ and $0<k<\lfloor p/2\rfloor$ there is a power of two $d<p$ with $P_k(1/d)\ne P_k(1)$. This extends [the interval statement](dyadic.md) to multiples of three with the strict definition of $J_p$. All integer positions are counted, including nonunits.

## From ordinary prefixes to odd positions

Return to primes $p\ge7$ and put $s=\lfloor p/3\rfloor$, $t=\lfloor p/6\rfloor$. Take one representative per pair of nonzero residues up to sign. Lean realizes this group as the subgroup of squares using $\{\pm x\}\mapsto x^2$. This supplies the concrete group and the smaller-prefix test needed in [PrefixTranspose.lean](PrefixTranspose.lean). Counting pairs $1\le j\le s$, $1\le i\le t$ with $xj=\pm i\bmod p$ in both orders gives
$$
 P_s(x)+P_s(2x)=s+t+P_t(1/x)\pmod2.
$$
If $P_s(4x)=P_s(x)$ held everywhere, the left side would be invariant under doubling. So would $P_t$, contrary to the lower-interval test. This proves `fourth_nonperiod_nat`.

For $0<3k<p$, $O_k(1)=0$. If the number of odd positions is odd, $1/2$ selects all of them. Otherwise take the largest power of two $D$ dividing their count and apply the odd-block calculation above. At $1/(4D)$ an odd number of positions are omitted from an even total, leaving odd weight. Either way $O_k$ changes somewhere under doubling, since invariance under doubling would imply invariance under every inverse power of two.

Finally $W=O_{\lfloor pA/3\rfloor}$ with $A=2B$ or $B$ according as $c=3$ or $6$. Multiples of $p$ contribute zero. Adding $2p$ to the cutoff leaves the sum unchanged by reflection. The cutoffs $n$ and $2p-1-n$ likewise give the same sum for $0\le n<2p$. Reducing $A$ modulo six leaves two cases.

* Odd $A$ gives $O_s$, already handled.
* Even $A$ gives $O_{\lfloor2p/3\rfloor}=P_s(x)+P_s(2x)$ by removing the even positions and reflecting the full prefix. Doubling invariance would force $P_s(4x)=P_s(x)$ everywhere.

This closes the elementary obstruction. The step from failure of a Lucas witness to invariance of $W$, the arithmetic descent and the cases $p=3,5$ lie outside these files.

## Reproducing the checks

Run `bash verify_dyadic.sh | diff - dyadic-lean.txt` in this directory with the repository's Lean 4.24.0 environment. [The script](verify_dyadic.sh) rebuilds the transpose dependency and all three new modules in a temporary directory. [The recorded output](dyadic-lean.txt) lists eleven declarations and their axioms. Each reports only propositional extensionality, classical choice and quotient soundness.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the arguments, formalization and checks.
