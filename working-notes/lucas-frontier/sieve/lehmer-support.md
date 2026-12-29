# Almost every prime support for Lehmer sequences

**Proof draft for independent review.** A support records which primes divide an index, forgetting how often each occurs. For almost every support we can choose all the multiplicities freely, even after we choose the sequence and make small changes to the prime set. The argument below extends the [Lucas support sieve](all-supports.md). We state separately what survives when the starting support can be *any large divisor* of a sampled integer.

## 1. Statements

Let $A=(\alpha+\beta)^2$ and $Q=\alpha\beta$ be coprime nonzero integers with $\alpha/\beta$ of infinite order. Write $\Delta=A-4Q$. For $n\ge1$ define the Lehmer numbers
$$
 W_n=
 \begin{cases}
 (\alpha^n-\beta^n)/(\alpha-\beta),&n\text{ odd},\\
 (\alpha^n-\beta^n)/(\alpha^2-\beta^2),&n\text{ even}.
 \end{cases}
$$
A witness is a prime outside $A\Delta$ which first divides the sequence at $n$ and has odd valuation in $W_n$. We normalize $A>0$ by multiplying both roots by $i$ if necessary. This negates $A,Q$ together and changes terms only by signs. Real and complex roots below refer to this normalization.

Fix $K>0$, $0<\varepsilon<1$ and put $\delta=\varepsilon/1000$. A squarefree integer $R>1$ is exceptional if **there exist** an admissible pair, a squarefree $S$ and an index $n$ such that
$$
 \max(A,|Q|)\le(\log R)^K,\quad
 D(R,S)=\frac{RS}{\gcd(R,S)^2}\le\exp((\log R)^{1-\varepsilon}),\quad
 \operatorname{rad}(n)=S
$$
and $W_n$ lacks a witness. Here $D$ is the product of all primes added or removed. All logarithms are natural.

**Counting supports.** We claim
$$
 \#\{R\le X:R\text{ exceptional}\}
 \ll_{K,\varepsilon} X(\log X)^{-\delta}. \tag{1}
$$
Thus one set of relative density one among squarefree integers works for **every** allowed sequence, **every** allowed change and **every** vector of positive exponents on the changed support. The bounds on coefficients and changes use the original $R$. Witness primes may vary.

**Counting multiples.** For a family $\mathcal E$ of starting supports consider the stronger bound
$$
 \sup_{N\ge1}\frac1N
 \#\{j\le N:\exists R\in\mathcal E,\ R>T,\ R\mid j\}
 \ll (\log T)^{-\delta}. \tag{2}
$$
Only $R$ has to divide $j$. We prove (2) with $\mathcal E$ consisting of exceptional supports under each of the following restrictions on the failures.

* Allow all the pairs above simultaneously, counting only failures at indices other than $p^a,2p^a$ for an odd prime $p$ and $a\ge1$.
* Fix one complex-root pair, counting failures at **all** indices. The implied constant may depend on that pair.
* Allow simultaneously the real-root pairs satisfying any of the sufficient conditions in §5, counting failures at **all** indices.

The simultaneous estimates have constants depending only on $K,\varepsilon$. The special budget $\exp((\log R)^{0.03})$ also admits the saving $1/1000$ of the Lucas sieve in both estimates. We leave (2) open for general real-root Lehmer sequences and for simultaneous variation of the complex-root pairs. To see why (1) alone is insufficient, even the set of all prime numbers satisfies a bound of the form (1), yet its multiples above any fixed prime cutoff have density one. Neither estimate implies finiteness of failures as in [Granville's question for Lucas sequences, §7](https://arxiv.org/abs/1212.6306).

## 2. From a missing witness to a positive square

On one scale $X<R\le X^2$ put $L=\log X$, $W=\log L$ and $E=\exp((2L)^{1-\varepsilon})$. Then $S>X/E$ and the coefficients are at most $(2L)^K$. We take $X$ sufficiently large. Use the homogeneous cyclotomic factor
$$
 C_n=\Phi_n(\alpha,\beta)=\alpha^{\varphi(n)}\Phi_n(g),
 \qquad g=\beta/\alpha.
$$
For $n>2$ this is an integer by symmetry and even degree. The normalized terms satisfy $W_{r+4}=(A-2Q)W_{r+2}-Q^2 W_r$ starting at $1,1,A-Q,A-2Q$, which also proves their integrality.

At any prime $q\mid C_n$ both roots are units after reduction. Indeed if $q\mid Q$, precisely one vanishes, and the homogeneous factor is a unit. The order of $g$ after reduction at any prime over $q$ is
$$
 H=n/q^{v_q(n)},\qquad H\mid q-1\text{ or }q+1.
$$
Indeed $\Phi_n$ reduces to $\Phi_H^{\varphi(q^{v_q(n)})}$, and $g+g^{-1}=A/Q-2$ makes Frobenius act by identity or inversion. If $q\nmid n$, order $n>2$ excludes $A\Delta$, makes both normalizing denominators units and gives first occurrence at $n$. The other divisor factors are units, so the valuation in $W_n$ is exactly that in $C_n$. These are the local calculations of [the Lehmer sieve](../../../dominoes/lucas-density.md#1-statement).

Call $q$ a return if $q\mid\gcd(n,C_n)$. For our large $S$ it has $q$ odd and $H>2$. Indeed $q=2$ forces $S\le6$, while order one or two forces $q\mid A\Delta$ and $S\le2q$. Hence $q\mid W_H$ and $S=q\operatorname{rad}(H)$. For a fixed pair and $S\le V$ the number of possibilities is
$$
 \ll_K\sum_{H\ge3}\min\left(HW,\frac{V}{H\operatorname{rad}(H)}\right)
 \ll_K W V^{7/8}.
$$
The first inequality uses $\log|W_H|\ll_K HW$ and the progressions $q\equiv\pm1\bmod H$ with $q\ge H-1$. For the second split at $V^{1/4}$ and use convergence of $\sum_H 1/(\sqrt H\operatorname{rad}(H))$. On $V<R\le2V$ each candidate $R$ divides uniform $j\le N$ with probability at most $1/V$. There are at most $E$ ways to toggle the primes of a given $S\le2VE$. Summing over dyadic $V$ and the $L^{O_K(1)}$ pairs costs $X^{-1/8+o(1)}$ on the scale.

Without returns a failure implies $C_n=\pm y^2$. For real roots the sign is positive by conjugate pairing of primitive roots of unity. For complex roots first exclude $p^a,2p^a$. There is then an odd $l\mid n$ with $n=l^j m$ and $m>2$, since the support is large. We have
$$
 C_n=\frac{\Phi_m(\alpha^{l^j},\beta^{l^j})}
 {\Phi_m(\alpha^{l^{j-1}},\beta^{l^{j-1}})}
 \equiv 1\bmod l .
$$
The denominator is a rational integer by even degree and symmetry. Its vanishing modulo $l$ would give order $m$ at $l$ and a return, and when $l\mid Q$ it is a unit directly. Frobenius therefore gives the congruence. Every prime dividing $y$ is $\pm1\bmod n$, giving $y^2\equiv1\bmod l$ and excluding the negative sign. The requirement $m>2$ avoids treating $\alpha+\beta$ as a rational integer.

## 3. A bound in the field of the ratio

Choose the orientation $|g|\le1$. Put $t=n/S$, $F=\Phi_S$ and $k=\mathbb Q(g)$. We have
$$
 C_n=\alpha^{\varphi(n)}F(g^t),\qquad
 \alpha^2=Q/g=\frac{A}{(1+g)^2}=\frac{\Delta}{(1-g)^2}\in k .
$$
Outside the excluded families there are at least two odd primes or $4\mid n$ and an odd prime. Thus $4\mid\varphi(n)$ and the prefactor is a square in $k$. This makes $F(g^t)$ a square in $k$, even when neither individual root belongs to $k$.

Use the [height bound for square values](height-gap.md) in this field. Give each place with $|g|_v<1$ its weight $-\log|g|_v/[k:\mathbb Q]$ in the product formula conventions of that note. The sum is the absolute logarithmic height $h(g)$. Write $\eta=\min_I |(\sum_{v\in I}w_v)/h(g)-1/2|$ over subsets of the small places with these weights $w_v$. Raising $g$ to $t$ preserves $\eta$. The theorem gives
$$
 t h(g)\eta^2\le 3(\log 2)\varphi(S).
$$
The polynomial has constant one, degree $\varphi(S)$ and simple roots on the unit circle. Northcott finiteness bounds $h(g)$ below absolutely since $[k:\mathbb Q]\le2$ and $g$ is nontorsion.

Here is why $\eta\ge L^{-O_K(1)}$. We write $u\parallel m$ for a positive divisor coprime to its complement. A subset containing the small real place can be replaced by its complement.

* For rational $g=b/a$ in lowest terms, $|b|<a$ and $h(g)=\log a$. Finite subset weights are $\log u$ with $u\parallel |b|$. The integers $u^2,a$ differ by coprimality. Both are polynomially bounded in $L$ by the rational root theorem applied to $QX^2-(A-2Q)X+Q$.
* Otherwise that primitive quadratic is the minimal polynomial up to sign. At every $q\mid Q$ its simple root zero modulo $q$ lifts to a root of valuation $v_q(Q)$, and the other root is its reciprocal. No other finite weights occur. Consequently finite subset weights are $\frac12\log u$ with $u\parallel |Q|$, and
$$
 2h(g)=\log(|Q|/|g|).
$$
For real irrational $g$ the number $|Q|/|g|$ is an irrational algebraic integer, since $Q/g$ satisfies $X^2-(A-2Q)X+Q^2=0$. Its distance to $u^2$ is bounded below by the reciprocal of a polynomial in $L$, by taking the norm of the difference and bounding the conjugate. For complex roots $|g|=1$ and $|Q|>1$ by nontorsion. Equality $u^2=|Q|$ is impossible by the unitary divisor condition.

Taking logs in these separations loses at most another polynomial factor. We conclude
$$
 n\le L^{O_K(1)} S\varphi(S). \tag{3}
$$
In particular all exponents are $O_K(L)$ even though no upper bound was imposed.

## 4. Applying the support sieve

We record the transfer because the full field of the roots enters some tests even though the height calculation used only $k$. We use [§§2–7 of the Lucas support sieve](all-supports.md#2-a-gap-inherited-by-every-support-divisor) as inputs.

**The gap.** With $j$ uniform through $N\ge X$, the same gap estimate excludes probability $O_\varepsilon(L^{-\delta})$, independently of all coefficients. At a successful trial put
$$
 t_i=L^{1-0.96\varepsilon}90^i,\qquad Y=e^{30t_i},
 \qquad 0\le i<\lfloor0.21\varepsilon W\rfloor .
$$
Every $R$ on this scale dividing $j$ and every corresponding $S$ have the form
$$
 R=B_0\prod_{u=1}^r p_u,\quad S=B\prod_{u=1}^r p_u,
 \qquad B_0\le Y^{1/15},\quad B\le E B_0,\quad
 p_u>Y^3,\quad 1\le r\le5W .
$$
The large primes are unchanged because $E<e^{t_i}$. Write $n=M\prod p_u^{a_u}$ with $\operatorname{rad}(M)=B$.

**Auxiliary primes.** Choose a prime $d\asymp L^{1-0.965\varepsilon}$ avoiding $2A Q\Delta B$. There are enough by the prime number theorem since $\omega(B)\le5W+\log E/\log2$ and $W\log E=o(d)$. Use the reduced classes modulo $4d|A\Delta|$ with
$$
 \ell\equiv1\bmod 4d,\qquad (A/\ell)=(\Delta/\ell)=1.
$$
At least a quarter of the classes above $1\bmod 4d$ remain, by the two quadratic characters. Both roots reduce to the prime field. The [uniform progression argument](all-supports.md#7-the-coefficients-may-vary-too) applies in each class because the modulus is polylogarithmic in $Z$ for $Y^{0.99}\le Z\le Y$. Before the nonpower test, primes $\ell\in(Z/2,Z]$ with
$$
 \ell-1=sR_\ast,\quad R_\ast>Z^{3/5}\ \text{prime},\quad 4d\mid s,\quad g^s\ne1
$$
therefore supply total weight $\sum (\log\ell)/\ell\gg_K(\log Y)/d$ over the dyadic intervals in this range. For the $g^s=1$ exclusion one uses $W_s$ at $s\le Z^{2/5}$, since $\ell$ avoids $2AQ\Delta$.

In the [weighted splitting bound](../../../dominoes/lucas-gaps.md#2-a-useful-supply-of-primes) take $F_0=\mathbb Q(\sqrt A,\sqrt\Delta)$ and $F_0(\zeta_d,g^{1/d})$. A $d$th root in $F_0$ would have degree at most four and height $O_K(W/d)=o(1)$, impossible by Northcott. Norm descent from $F_0(\zeta_d)$ gives degree at least $d(d-1)$ over $\mathbb Q$ after adjoining the radical. The log root discriminant is $O_K(W)$ by the cyclotomic conductor and the two separate radical steps for the integral roots $\alpha,\beta$, as in the linked argument. All conjugates of $g$ are $g$ or $g^{-1}$. Thus the primes where $g$ is a $d$th power split completely, costing weight
$$
 O_K((\log Y)/d^2+W)=o((\log Y)/d).
$$
Some interval retains $\gg_K Z/(d\log Z)$ tests. Each $R_\ast$ occurs at most $Z^{2/5}$ times. Keeping one prime per $R_\ast$ leaves at least $Y^{0.59}$ tests since $0.99\cdot0.6=0.594$.

**Local test and count.** At each such prime write $g^{M/B}=\gamma\zeta$ with $\gamma^s=1$ and $\zeta$ of order $R_\ast$. The component of order $R_\ast$ survives because all prime divisors of $M/B$ divide $B<R_\ast$. Also $d\mid\operatorname{ord}(\gamma)$ since $g$ was a nonpower and $d\nmid M/B$. This is needed for $r=1$. For $b_u\in\{a_u-1,a_u\}$ put $m_b=\prod p_u^{b_u}$. The exact identity is
$$
 C_n=\alpha^{\varphi(n)}
 \prod_b\Phi_B((g^{M/B})^{m_b})^{(-1)^{\sum_u(a_u-b_u)}} .
$$
Here $\Phi_M(X)=\Phi_B(X^{M/B})$. The prefactor is square in $\mathbb F_\ell$ since $\alpha$ reduces there. Each factor is nonzero modulo $\ell$ since $p_u>R_\ast$ and $R_\ast>B$. The quadratic tests of [§§4–6](all-supports.md#4-reducing-the-degree-to-the-radical) now apply verbatim. Their hypotheses use only the displayed decomposition, the order conditions, $B\le Y^{1/15+o(1)}$, and the bounds on $r,a_u$.

For clarity, those estimates bound the failing tuples in dyadic boxes $[U_u,2U_u)$, $U_u>Y^3/2$, by
$$
 \ll (1+r)4^rY^{-0.59}\prod U_u .
$$
Before conditioning on the gap, each tuple costs probability at most $1/(B_0\prod U_u)$. For fixed $B_0,i$ with $\omega(B_0)+r\le5W$ the choices of pairs, toggles, powers and boxes cost $\exp(O_K(W^2+W\log E))=Y^{o(1)}$ by (3). Summing $1/B_0$ costs $O(\log Y)$. Summing the trials, restoring the exclusions and summing $X=T,T^2,T^4,\ldots$ proves (2) for the first family in §1.

For the stated special budget take $t_i=L^{0.04}90^i$ for $0\le i<\lfloor0.21W\rfloor$, $d\asymp L^{0.035}$ and $E=\exp((2L)^{0.03})$. The gap estimate then costs $O(L^{-1/1000})$ as in the original parameters of the Lucas sieve. The margins $W\log E=o(d)$ and $dW=o(t_0)$ are preserved.

**Recovering (1).** Take $N=X$, $T=\sqrt X$ and use (2) with $j=R$ for the already covered indices. Smaller $R$ cost at most $\sqrt X$. For a remaining failure with $\sqrt X<R\le X$, we have $S=p$ or $2p$. Write $E_X=\exp((\log X)^{1-\varepsilon})$. Then $p\ge R/(2E_X)>E_X$, so $p\mid R$ and $R=bp$ with $b\le2E_X$. The total count is at most
$$
 \sum_{b\le2E_X}\pi(X/b)\ll \frac{X\log(2E_X)}{\log X}
 \ll X(\log X)^{-\varepsilon}.
$$
This count is independent of all coefficients and exponents. It proves (1).

There is a shorter route to (1) alone. On the scale $\sqrt X<R\le X$ the gap leaves $B_0\le\exp(O((\log X)^{1-0.015\varepsilon}))$. Discarding every case $r=1$ costs $O(X(\log X)^{-0.015\varepsilon})$ by the same prime count over $B_0$. Each remaining changed support contains two large odd primes. For $r\ge2$ one needs only the component of order $R_\ast$ in the local test. The [auxiliary-prime estimate](../../../dominoes/lucas-density.md#2-uniform-supply-of-auxiliary-primes) in the single progression $\ell\equiv1\pmod{16|A\Delta|}$ suffices, with no splitting estimate for a radical extension. Its polylogarithmic loss is absorbed by the power saving.

## 5. When the divisor estimate also covers the two remaining families

For **one fixed complex-root pair**, the [tower estimate](tower-signs.md#5-every-fixed-power-of-two-as-a-multiplier) with multipliers 1 and 2 bounds the number of primes $p\le x$ failing at any $p^a$ or $2p^a$ by $x/(\log x)^{3/2-o(1)}$. For large $R>T$ such a failure forces $p\mid R$ and $p>\sqrt T$ by the preceding argument with $R$ in place of $X$. Thus partial summation bounds the probability of seeing any such $p\mid j$ by $O((\log T)^{-1/2+o(1)})$. This establishes (2) for the fixed pair. That input uses prime equidistribution at an angle depending on the pair.

For **real roots**, (2) holds simultaneously for the allowed pairs satisfying at least one of the following sufficient conditions.

1. $A$ or $\Delta$ is a square.
2. At some prime $q\mid Q$, the integer $A$ is a nonsquare in $\mathbb Q_q$.
3. $Q\equiv2\bmod4$, or $Q$ is odd and $A\equiv2,3\bmod4$.

**The first two conditions.** In case 1, $\alpha^2$ is a square in $k$ by the corresponding formula in §3. For case 2 we may restrict to $p\equiv3\bmod4$ and $a\ge2$. For $p\equiv1\bmod4$ the prefactor is already a square, and $a=1$ already satisfies (3). If $g$ is rational then $A$ is a square. Indeed for $g=b/a_0$ in lowest terms, $A/Q=(a_0+b)^2/(a_0 b)$ is reduced and $A>0$. Otherwise use the small place above $q$ in §3, where the completion is $\mathbb Q_q$. Here $v_q(g^t)\ge3$ since $t=p^{a-1}$. Hence $F(g^t)\equiv1\bmod q^3$ is a local square, including at $q=2$. But $\alpha^{\varphi(n)}$ has the nonsquare class of $A$ because $\varphi(n)/2$ is odd. This contradicts the positive square after excluding returns. In both cases the remaining failures meet (3), so the entire sieve of §4 applies.

**The third condition.** We explain the uniformity in this variant of the [shared exponent period argument](tower-subgroup.md). After excluding returns a failure requires a positive square. For $2p^a$ change the roots to $\alpha,-\beta$, replacing $(A,Q)$ by $(\Delta,-Q)$. This preserves the condition and reality, and the new homogeneous factor at $p^a$ is the original one at $2p^a$. Thus it suffices to rule out squares of the quotient $W_{p^a}/W_{p^{a-1}}$ for each of the two real pairs outside a small set of primes.

There is a fixed reduced progression of test primes $d>3$ with $W_d\equiv3\bmod4$ for each row below. Here $W_d>0$ by reality and odd $d$.

| Coefficients | Test progression |
|---|---|
| $Q\equiv2\bmod4$ | $d\equiv1\bmod4$ |
| $Q$ odd, $A\equiv2\bmod4$ | $d\equiv5\bmod192$ |
| $Q\equiv3\bmod4$, $A\equiv3\bmod4$ | $d\equiv5\bmod192$ |
| $Q\equiv1\bmod4$, $A\equiv3\bmod4$ | $d\equiv7\bmod192$ |

For the first row the recurrence gives $W_d\equiv A^{(d-1)/2}-2\bmod4$ for odd $d\ge3$. For odd $Q$, the recurrence on odd indices starts at $1,A-Q$ and has invertible transition matrix modulo four. Its order divides $|\mathrm{GL}_2(\mathbb Z/4)|=96$, so $192$ is a period in the original index. Substitution at 5 and 7 gives the table.

Here is the [opposite residue identity](tower-subgroup.md#1-opposite-residues) in the real setting. Put $m=W_d$. Modulo $m$ both roots are units since $(m,Q)=1$, and $S_d(g)=0$ for $S_j(X)=1+X+\cdots+X^{j-1}$. In particular $g^d=1$. For nonzero $r\bmod d$ choose any positive odd lift $j$ and put
$$
 F_d(r)=\left(\frac{Q^{-(j-1)/2}W_j}{m}\right)
$$
using the Jacobi symbol. The numerator equals $g^{-(j-1)/2}S_j(g)$ in the ring of integers of the root field modulo $m$. It depends only on $j\bmod 2d$ and changes sign under $j\mapsto2d-j$ for $0<j<2d$. The congruences descend to the rational integers. At every prime over a divisor of $m$ the reduced order is $d$ or 1. In the latter case the characteristic is $d$ by $S_d(1)=d$. Thus $S_j(g)$ is always a unit. Since $m\equiv3\bmod4$, we have $F_d(-r)=-F_d(r)$ and neither value is zero.

For $r=p\bmod d$ nonzero, the quotient has symbol
$$
 \left(\frac{Q}{m}\right)^{(p-1)/2}F_d(r^a)F_d(r^{a-1}),
$$
as $p^{a-1}$ is odd. Fixing $p\bmod4$ and $a\bmod(d-1)$, exactly one of the last two factors changes sign under $r\mapsto-r$. Hence a square forbids half the nonzero residues.

To see why the count is uniform, take $Y=(\log x)^{1+\nu}$ for a small absolute $\nu>0$ and $J=\lfloor Y^{1-2\nu}\rfloor!$. Each of the finitely many progressions supplies $\gg Y/\log Y$ primes in $(Y/2,Y]$. By [§3 of the same argument](tower-subgroup.md#3-many-test-primes-share-one-period), at most $O((\nu+o(1))Y/\log Y)$ primes in the entire interval have $d-1\nmid J$. Choose $\nu$ small enough to retain a positive proportion in every row.

For $p>\sqrt x$ and each choice of $p\bmod4,a\bmod J$, these tests also forbid zero. Each large-sieve weight is at least one. With $D\gg Y/\log Y$ tests and $h=\lfloor\log x/(2\log Y)\rfloor$, the large-sieve denominator is at least $\binom Dh\ge x^{\nu/(2(1+\nu))+o(1)}$ by [§4](tower-subgroup.md#4-spending-the-shared-period). There are only $4J=x^{o(1)}$ choices. This bounds the number of possible prime bases up to $x$ by $O(x^{1-c})$ for some absolute $c>0$, including the small bases trivially. All constants are uniform since only the listed progressions and the number of forbidden residues enter the bound.

On a scale $X<R\le X^2$ the relevant prime divides $R$ and exceeds $\sqrt X$. Summing its reciprocal by partial summation costs $O(X^{-c/2})$ per pair, which absorbs the $L^{O_K(1)}$ pairs. This finishes case 3 and the stated divisor estimates.

## 6. Why a larger field can lose the height bound

Take $A=73$, $Q=4$, so $\Delta=57$ and
$$
 \alpha=(\sqrt{73}+\sqrt{57})/2,\quad \beta=(\sqrt{73}-\sqrt{57})/2,
 \qquad g=(65-\sqrt{4161})/8 .
$$
Here $k=\mathbb Q(\sqrt{4161})$ and the full field is $k(\sqrt{73})$, a genuine quadratic extension. For $p\equiv3\bmod4$ at $p^a$ and $2p^a$, the prefactor has the nonsquare class of $73$ in $k$. Enlarging the field makes that class square.

![The two weights split in half in the larger field.](lehmer-support.svg)

In $k$ the only small places are one real place and one above 2. Their normalized shares are $1-f,f$ with $f=\log 4/\log(4/g)\approx0.3324$. Both places split in the full field, since $73>0$ and $73\equiv1\bmod8$. Each weight splits equally, so taking one place over each gives exactly half. The minimum gap in the full field is zero. This example shows a limitation of the height argument. It does not exhibit a failure of the witness property.

Run `python3 -B audit_lehmer_support.py` with Python 3.10+, SymPy and assertions enabled for the [local checks](audit_lehmer_support.py). The checks cover 1,298 cyclotomic products, 1,025 Frobenius congruences, 435 local orders, 2,062 progression values, 1,880 opposite Jacobi pairs and the example above. They do not certify the asymptotic estimates. The proof relies on the linked research drafts and awaits independent review. No priority claim is made.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the mathematics, exposition and checks.
