# When the unit filter preserves a doubling test

Removing multiples of a new prime $q$ replaces a parity count by its sum with a translate. If that translate generates doubling up to sign, an odd cycle prevents the two counts from cancelling everywhere. This gives a version of [the dyadic obstruction](dyadic-lean.md) with **all** nonunits removed and no bound on the number or exponents of the extra primes.

## The checked statement

Let $p\ge7$ be prime, $M=2pB$ with $B>0$ and $3\nmid B$, and $c=3$ or $6$. Assume

1. $2^h=\pm1\bmod p$ for some odd positive $h$. This holds, for instance, when $p\equiv3\bmod4$ by taking $h=(p-1)/2$.
2. For each prime $q\mid B$ other than $2,p$, some power of $q$ equals $\pm2\bmod p$. The exponent may depend on $q$.

For least nonnegative residues define
$$
 J_p(y)=[p<3(y\bmod p)<2p],\qquad
 W(x)=\sum_{1\le j,\ cj<M,\ \gcd(j,M)=1} J_p(xj)\pmod2.
$$
Then there exists $0<x<p$ with $W(2x)\ne W(x)$. This is `unit_nonperiod` in [DyadicSieve.lean](DyadicSieve.lean). The stronger `unit_detects` permits any further finite sequence of replacements $f(x)\mapsto f(x)+f(rx)$ for nonzero residues $r$ with some power equal to $\pm2$. These include $q^{-1}$ for the extra primes in hypothesis 2.

For example, at $p=7$ any collection of extra primes other than $3$ with residues $2,3,4,5$ modulo seven meets the hypotheses. The collection can vary freely among those primes.

![The test at 7 changes under doubling after excluding multiples of 5 and 11, but vanishes when multiples of 13 are also excluded.](dyadic-sieve.svg)

## Proof

Write $T_q f(x)=f(qx)$. Initially retain all odd positions prime to $p$. By [folding the cutoff](dyadic-lean.md#from-ordinary-prefixes-to-odd-positions), the initial count $F_B$ is the parity over the odd positions through $\lfloor p/3\rfloor$ if $c=6$ and $B$ is odd, and through $\lfloor2p/3\rfloor$ otherwise. Hence $F_B=F_{B/q}$ whenever $q$ is an extra prime. In each case the dyadic test shows $F_B$ changes under doubling.

Now exclude multiples of an extra prime $q$. Writing $j=qi$ gives a count at $B/q$ with argument $qx$. All previous exclusions remain unchanged because their primes differ from $q$. Induction on the set of excluded primes therefore gives
$$
 W=\prod_{q\mid B,\ q\ne2,p}(1+T_q)F_B
$$
with each distinct extra prime used once. The product formula itself needs neither orbit hypothesis.

All these functions satisfy $f(-x)=f(x)$. Suppose one factor $1+T_q$ restores doubling invariance and put $g(x)=f(2x)+f(x)$. Commutativity gives $g(qx)=g(x)$. By hypothesis 2 and symmetry, $g(2x)=g(x)$, so $f(4x)=f(x)$. Writing $h=2k+1$ in hypothesis 1 now gives
$$
 f(2x)=f(4^k\cdot2x)=f(\pm x)=f(x).
$$
Thus $f$ already had doubling invariance. Applying the contrapositive at each step proves the claim.

## Where the hypotheses matter

* If $q=\pm1\bmod p$, its factor vanishes on every even function. This explains the last row in the picture.
* With $p=17$, $B=19\cdot53$ and $c=3$, both extra primes equal $2$ modulo $17$, but the order of $2$ up to sign is four. Here $F_B=(1+T_2)P_{\lfloor p/3\rfloor}$ by the same folding identity. Thus $(1+T_2)W=(1+T_2)^4P_{\lfloor p/3\rfloor}=0$, since $2^4=-1\bmod17$. This example shows that hypothesis 2 alone would be insufficient.

The result concerns a projected parity sum. An arithmetic application needs a proof that failure of a Lucas witness forces the required invariance, including any local terms at the additional primes. The examples illustrate the limits of the statement and are separate from the Lean checks.

Run `bash verify_dyadic_sieve.sh | diff - dyadic-sieve-lean.txt` here with the repository's Lean 4.24.0 setup. [The script](verify_dyadic_sieve.sh) rebuilds the dependencies in a temporary directory. [The recorded output](dyadic-sieve-lean.txt) lists seven declarations using only propositional extensionality, classical choice and quotient soundness.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the arguments, formalization and checks.
