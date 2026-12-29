# Pairing test primes for arbitrary fixed multipliers

**Update.** The later [height argument](free-prime.md) gives a proposed effective finiteness proof for every fixed multiplier. This note records the earlier sieve approach.

**Proposed theorem.** Fix coprime nonzero integer coefficients $P,Q$ with $P^2<4Q$ and nontorsion characteristic-root ratio. At an exceptional index of $U_{n+2}=PU_{n+1}-QU_n$, $U_0=0,U_1=1$, no prime outside the discriminant first occurs with odd multiplicity. For every fixed positive $M$,
$$
 \#\{p\le X:\ p\text{ prime},\ Mp\text{ exceptional}\}
 \ll_{P,Q,M} \sqrt X (\log X)^2 .
$$
This strengthens the bound for multipliers with an odd part greater than one in the [first sieve draft](prime-sieve.md). For powers of two retain the sharper $\sqrt X\log X$ estimate there. See [growing multipliers](uniform.md) for a uniform version giving a positive density of successful indices among all integers.

## 1. A two-class test

Write $M=2^aD$, $D$ odd, and $Y=\sqrt X$. Use §§1–2 and equations (1)–(4) of the [first sieve draft](prime-sieve.md), with test primes $Y<r\le2Y$, $r\equiv1\bmod12$. Discard $p\le2Y$ and the finitely many $p\mid\Delta U_M$. Here $\eta$ is the irrational angle in that proof. Set
$$
 \mathcal T=\{D/e:e\mid\operatorname{rad}(D)\},\qquad
 Z(c)=\sum_{t\in\mathcal T}\lfloor\eta tc\rfloor\bmod2.
$$
Fix one of the two bits $\tau=Z(p)$. For an odd positive integer $c<r$ consider the residue $p\equiv c\bmod r$. At an exception, the difference of the two sides of (3) must vanish. This difference has the form
$$
 B_r(c)=(Z(c)+\tau)\lfloor\eta r\rfloor+H_c(r)\pmod2,
 \qquad H_c(r+12Dc)=H_c(r)
$$
where periodicity means agreement between admissible tests in the same residue class.

Indeed $F_r(tp)=F_r(tc)$ since these arguments agree modulo $2r$. Substitute the rectangle identity (2) at $tc$ and $t$. The rational cutoffs in $\Lambda$ give even $L_\lambda(r)$ since $r\equiv1\bmod12$. The terms $L_\eta(t)L_\eta(r)$ cancel with those in $C_r$, leaving the stated coefficient. The other floor sums have denominators dividing $Dc$, hence period dividing $2Dc$ modulo two. In the Jacobi term of (4), replace $2^p$ by $2^c$ modulo $2^r-1$. Each of $\Phi_D(2^c),\Phi_D(2)$ divides $2^{Dc}-1$ and is coprime to $2^r-1$ because $r\nmid Dc$. Quadratic reciprocity gives the same symbol for any test prime in this progression. In particular **the input $c$ need not be prime**.

## 2. One exclusion for every pair

Let $z=1-\tau$. Choose two sets of test primes as follows. The last column denotes real remainders.

| Test | Range | Residue modulo $24D$ | Remainder of $\eta$ times the test modulo $24D$ |
|---|---|---|---|
| $r$ | $(Y,5Y/4)$ | $1$ | $(0.1,0.2)$ |
| $r'$ | $(7Y/4,2Y)$ | $1+12D$ | $12z+(1.3,1.4)$ |

Each set has $\gg_{P,Q,M}Y/\log Y$ elements by Vinogradov's theorem on irrational multiples of primes in fixed progressions, as in the first draft. For any pair take
$$
 c=\frac{r'-r}{12D}.
$$
This is odd, positive and less than both tests. The two tests agree modulo $12Dc$, so their periodic terms are equal. Their $\lfloor\eta r\rfloor$ bits are opposite. Also $\lfloor\eta Dc\rfloor\equiv z\bmod 2D$ by subtracting the real remainders and dividing by 12. By inclusion-exclusion $Z(c)$ counts the integers prime to $D$ up to this cutoff, modulo two. Each block of length $2D$ contributes evenly, so $Z(c)=z$. Consequently
$$
 B_r(c)+B_{r'}(c)=1\pmod2.
$$
One of the tests therefore forbids the residue $c$. This is the gain from pairing. Each forbidden test-residue pair produced here determines its partner uniquely by adding or subtracting $12Dc$, since the two windows are disjoint.

### A numerical illustration

Take $P=1,Q=2,M=D=3$. Then $\eta=\arccos(-3/4)/(2\pi)$, $\mathcal T=\{1,3\}$. Here are two pairs satisfying the required difference and parity tests. The boxes above are sufficient to generate many such pairs, but the example only needs the resulting parities.

| Class $\tau$ | Tests $(r,r')$ | $c=(r'-r)/36$ | Two angle floors | $Z(c)$ |
|---|---|---:|---|---:|
| 0 | 73 and 109 | 1 | 28 and 41 | 1 |
| 1 | 433 and 613 | 5 | 166 and 235 | 0 |

For the second row, the floors at 5 and 15 are 1 and 5. Their sum is even. The two tests therefore disagree about residue 5 in class 1. This excludes one residue at one test prime. Repeating the construction produces many distinct exclusions.

## 3. Count the survivors

Write $b_r$ for the number of forbidden residues at test $r$. The pairing gives $\sum_r b_r\gg Y^2/(\log Y)^2$. If a set $A$ of $T>0$ remaining exceptional primes has the fixed bit, Cauchy–Schwarz on the at most $r-b_r$ occupied classes and additive orthogonality imply
$$
 \sum_{j=1}^{r-1}\left|\sum_{p\in A}e^{2\pi i jp/r}\right|^2
 \ge \frac{b_r T^2}{r-b_r}.
$$
The additive large sieve bounds the sum over tests by $(\lfloor X\rfloor+4Y^2)T$. Since $r\le2Y$, this gives $T\ll Y(\log Y)^2$. Sum over the two bits and restore the discarded primes. No independence of the tests is assumed.

This is a written argument. See the [exact checks](check_pairs.py) and [log](pairs.txt) for the finite identities.
