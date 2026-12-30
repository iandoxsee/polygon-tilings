# Halving with two ramified primes and one place over two

**Computer-assisted proof draft.** Doubling can visit every invertible residue up to sign even for a composite modulus. Then the [character sums over doubling orbits](joint-signs.md#6-a-blind-spot-of-the-entire-test) lose all their comparisons. This is precisely where we can choose a global half of an elliptic curve point to agree with a prescribed local half.

There are two difficulties. A returning prime can affect some conjugates but leave others alone. Also the narrow class number need not be odd. We choose the four branches inside a single inertia orbit, and use the real embeddings to eliminate the remaining square classes. At 655 just **two** unknown real sign bits survive, and the least root of the cubic determines them both.

![Each of the three roots is least somewhere in both rows of embeddings.](composite-half.svg)

## 1. Statement

Let $P,Q$ be coprime nonzero integers, the roots of $X^2-PX+Q$ distinct with nontorsion ratio, and $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime outside $P^2-4Q$ first dividing $U_n$ at $n$ with odd valuation there.

For odd primes $p<q$ put $N=pq>30$. Suppose doubling generates $G=(\mathbb Z/N)^\times/\{\pm1\}$. **The finite tests below suffice for witnesses for all coefficients and all**
$$
                  n=2^a p^b q^c,\qquad a\ge0,\quad b,c\ge1.
$$
The tests pass at each of the following supports, with no additional field hypotheses in these examples.

| $N$ | $p,q$ | $d=\varphi(N)/2$ | Period $h$ used below |
|---|---|---:|---:|
|69|3,23|22|1|
|95|5,19|36|2|
|115|5,23|44|1|
|235|5,47|92|1|
|413|7,59|174|1|
|517|11,47|230|1|
|655|5,131|260|2|
|917|7,131|390|1|

Only $N,2N$ need to be proved. [Sampling](index-reduction.md) at stride $n/N$ for odd $n$ and $n/(2N)$ otherwise takes the coefficients to $\alpha^L+\beta^L,Q^L$, with $\alpha,\beta$ the original roots and $L$ the stride. Every prime of $L$ divides the sampled index, so a sampled first appearance has the full required rank in the original sequence. Both signs of the discriminant are allowed.

The criterion does not assert that every transitive pair passes. Throughout the proof we use the [polarization lemma](polarization.md#1-the-statement) for cyclic real cyclotomic fields and the [elliptic half calculation](half.md#the-one-digit-calculation). The argument depends on these proof drafts.

## 2. What the signs determine

Write $K=\mathbb Q(\zeta_N)^+$, $\eta_j=\zeta_N^j+\zeta_N^{-j}$, $\sigma(\eta_j)=\eta_{2j}$. There is just one place over two, unramified of degree $d$. Index real embeddings by $\sigma^i$, with $i$ modulo $d$. Let $B=\mathcal O_K/2$ and use the negative sign vector $S(x)$ together with the digit
$$
              L(x)=(\sigma x-x^2)/(2x^2)\bmod2
$$
on dyadic units, removing powers of two of even valuation. Both maps take products to sums. For $x$ of even valuations at every finite place and $u$ a unit, [Hilbert reciprocity](one-unit.md#2-the-forced-zero) gives
$$
          S(x)\cdot S(u)=\operatorname{Tr}_{B/\mathbb F_2}(L(x)L(u)). \tag{1}
$$
Zero digit means a square modulo four after removing the even valuation. The associated quadratic algebra is then unramified or split at two, by the usual polynomial for $(1+\sqrt{1+4w})/2$.

**Period test.** Use $-1$ and circular units $E_v(\zeta_t)$ with $t=p,q,N$, $3\le v<t$ odd and prime to $t$, where
$$
 E_v(Z)=Z^{(1-v)/2}(1-Z^v)/(1-Z).
$$
Require their sign span to contain $e_i+e_{i+h}$ for all $i$ and some power of two $h$ dividing $d$. Here $e_i$ denotes a coordinate vector. Thus (1) determines the signs of any $x$ of even valuations up to one bit per residue class of $i\bmod h$. In particular $L(x)=0$ implies $h$-periodic signs.

**The ordinary class number is odd under this test.** A single sign bit need not kill the sign of $-1$. Apply polarization to the sum of the two sign bits at the identity and $\sigma$. This multiplies the reversed circular sign row by $1+\sigma$ up to translation. The factor is invertible on the ordinary class group modulo two by the argument just below. After cancellation each reversed circular sign row annihilates $C=\mathrm{Cl}(K)/2\mathrm{Cl}(K)$ in the binary group ring. The generator $-1$ is also circular, being $E_{2N-1}(\zeta_N)$. The test therefore implies $(1+\sigma^h)C=0$. But $1+\sigma$ is invertible on $C$ since a nontrivial fixed character would give a totally real abelian extension of $\mathbb Q$ unramified over $K$, hence inside $K$ by the conductor argument in [polarization, §3](polarization.md#3-separating-the-two-inputs). Since $1+\sigma^h=(1+\sigma)^h$ we have $C=0$. Consequently an $x$ of even valuations, zero digit and positive at every real embedding is square in $K$ by the ordinary Hilbert class field theorem.

## 3. Making the returning prime harmless

Set $s=1,-1$ at $N,2N$ respectively, and put
$$
 z=s(P^2/Q-2),\qquad D_j=sQ(z-\eta_j),\qquad l=(p-1)/2,\quad \tau=\sigma^l .
$$
At a failure all $D_j$ have even valuation outside $q$ by the [first appearance argument](block-dichotomy.md#1-the-dichotomy). The kernel of projection onto $(\mathbb Z/p)^\times/\{\pm1\}$ is the inertia subgroup at $q$ and is generated by $\tau$. Indeed in the full field the inertia at $q$ changes only the $q$ component. In particular $\tau$ fixes every place over $q$. Thus $\tau D_1/D_1$ has even valuations everywhere. This includes the case $q\equiv\pm1\bmod p$ in which ignoring a returning prime would be unsafe.

**Test for $Q\equiv2\bmod4$.** Here $P$ is odd and $D_j\equiv1+2\eta_j\bmod4$. Use (1) for $\tau D_1/D_1$ with digit $\eta_1^2+\eta_{2^l}^2$ in $B$. In increasing order of folded indices $|2^i|_N=\min(2^i\bmod N,-2^i\bmod N)$, the signs of $D_1$ form a prefix or its complement since the traces are decreasing. For each prefix $F$, require that $F_i+F_{i+l}$ disagree with (1) for some unit. Complementing $F$ does not change the comparison.

**Other coefficients.** Choose a center and parameter as follows.

| Coefficients | $z_0$ | $w$ | Depth $m=v_2(w)$ |
|---|---|---|---|
| even $P$ | matching $\pm2\bmod8$ | $z-z_0$ | $\ge3$ |
| $4\mid Q$ | $\infty$ | $1/z$ | $\ge2$ |
| odd $P,Q$ | $-c$, $c=\pm1$ congruent to $sQ\bmod4$ | $z-z_0$ | $\ge2$ |

Equality with the center is excluded by nontorsion. Set $T_j=(z-\eta_j)/(z_0-\eta_j)$ at finite centers and $T_j=1-w\eta_j$ at infinity. The ratio $x=\tau T_1/T_1$ has even valuations. The new denominators at $\pm2$ have square ratios by the sine and cosine identities, and those at $\pm1$ are units except possibly at $q$ when $p=3$. Indeed vanishing of $1\pm\eta_j$ would require the reduced root to have order dividing six, so the exception cancels by inertia. Also $T_j\equiv1\bmod4$ at two.

Now $S(x)$ has period $h$ by (1). The product $\prod_{i=0}^{2h-1}\tau^i x$ has zero sign vector, since translation by $hl$ preserves every $h$-periodic vector. The product still has zero digit and even valuations, so
$$
                      \tau^{2h}T_1/T_1\in K^{\times2}.
$$

More generally choose a multiple $k$ of $2\operatorname{lcm}(h,l)$. Then $\sigma^k T_1/T_1$ is square by the same argument, pairing terms $k/(2l)$ steps apart. We use $k=2hl$, shortened to $k=hl$ when both $h$ and $l$ are even. By multiplication of translates **all $T_i$ in the orbit $\langle2^k\rangle$ have the same square class**.

## 4. A quartet with uniform bad reduction

Choose four indices in $\langle2^k\rangle$ distinct modulo signs at $q$. Denote their traces in order by $a,b',k',f$. They coincide modulo signs at $p$ in the sense of their indices. This forces every pairwise trace difference to have valuation one above $q$ and zero elsewhere. Indeed up to a root of unity the difference is a product of $1-\zeta_N^{i+j}$ and $1-\zeta_N^{i-j}$. Exactly one factor has order-$q$ root, the other a primitive order-$N$ root. The latter factor is a unit. The full field and its real subfield have the same ramification index at $q$ since complex conjugation acts nontrivially on $\zeta_p$.

Use twist $u=\prod_{v=a,b',k',f}(1-z_0v)$ for $z_0=\pm1$ and $u=1$ otherwise. At $p=3,z_0=-1$ each twist factor has valuation one at $q$ by the quotient $(1-\zeta_N^{3i})/(1-\zeta_N^i)$ up to a unit. At every other choice the twist is a unit, by the same order argument as above. The quartic and cubic are
$$
 Z^2=u\prod_v(z-v),\quad Y^2=X(X-r)(X-t),\quad
 r=u(a-b')(f-k'),\quad t=u(a-k')(f-b'),
$$
$$
 M=u(f-b')(f-k'),\qquad X=M(z-a)/(z-f),\qquad Y=M(f-a)Z/(z-f)^2.
$$
A point $C$ exists over $z_0$ by the reference square ratios or twist, taking the limit at infinity. There is also a point $A$ above $z$ since the product of the four $T_i$ is square. At infinity the extra factor $z^4$ is square. These are distinct points and both have dyadic unit ordinates.

All Kummer coordinates of a global cubic point, namely $X-e$ for $e=0,r,t$, have even valuations. Use ones at infinity and replace a zero by the product of the other two. In fact $r,t,r-t$ have common valuation two or six above $q$ and zero elsewhere. Thus locally one can first rescale $X$ and the roots by the inverse square of a power of a uniformizer to separate the roots. A denominator then has equal valuation in the three coordinates, and otherwise at most one valuation is positive. The cubic equation proves the claim.

**Least-root test.** In each residue class of embeddings $i\bmod h$, require that each of $0,r,t$ is least somewhere. This is a test on the quartet and twist alone. At an embedding where $e$ is the least root its Kummer coordinate is positive, including the replacement case. Therefore for a point whose three coordinates have zero digit, all coordinates are totally positive by period $h$, and hence are squares by §2. This is the only global divisibility criterion we need.

## 5. All depths use the same last step

Here and in the tests we take residues in $B$. Write
$$
 A_v=1/(z_0-v)\quad\text{or}\quad A_v=v\text{ at infinity},
 \quad S_*=\sum_v A_v,\quad
 R_0=(A_a+A_{b'})(A_f+A_{k'}),\quad T_0=(A_a+A_{k'})(A_f+A_{b'}).
$$
Denote the formal parameter by $W=-X/Y$. Write $D=dX/dw$ and $y_0=Y(C)$ at the center. The [center calculation](half.md#synchronizing-the-local-choices) is a substitution using only dyadic units. It gives $r(D/y_0)^2=R_0$, $t(D/y_0)^2=T_0$ and $(Y(A)/y_0)^2=1+wS_*+O(w^2)$ where the first coefficient is taken in the local integers and reduces to $S_*$.

For **depth $m\ge3$** choose the global sign of $A$ so $Y(A)/y_0$ is one modulo four. There is only one dyadic place. The slope for $A-C$ has valuation $1-m$, giving a formal point of depth $m-1$ with leading residue $D/y_0$. For **depth two**, require $S_*\ne0$, put $b_0=(Y(A)/y_0-1)/2\bmod2$ and solve $b_0^2+b_0=S_*$. If impossible this excludes the row. Otherwise the two signs realize both solutions. The slope now has valuation $-1$ and the leading residue is $D/(y_0(1+b_0))$. Indeed in both cases $W$ has the same leading term as the inverse slope, and the denominator of the slope is $Dw+O(w^2)$.

Every formal global point has zero Kummer digits since
$$
                W^2(X-e)=1+(r+t-e)W^2+O(W^4).
$$
It has a global half by the least-root test and the [explicit half formula](half.md#the-one-digit-calculation). At depth at least two a local formal half exists one level lower, preserving the leading residue. The doubling series is $2W+O(W^3)$ with integral coefficients, so on substituting $W=2v$ it is $4v$ modulo eight, and division by four gives derivative one modulo two. Since all two-torsion is rational, a global half may be adjusted by a single torsion point to equal that local half. Iterate to depth one, then take one further global half.

**Final test.** Use $R,T=R_0,T_0$ in the deep case, and divide both by $(1+b_0)^2$ in the shallow case. The [one-digit equations](half.md#the-one-digit-calculation) for the last half require
$$
 i^2+i=R,\qquad j^2+j=T.
$$
A nonzero trace of either suffices for exclusion. Otherwise put $D_r=L(r),D_t=L(t),D_s=L(r-t)$. The first two Kummer digits of a half are
$$
 x=R+T+i^2D_r+j^2D_t,\qquad
 y=T+i^2(1+D_r)+(i+j)^2(1+D_s).
$$
All four choices of $i,j$ are realized if a global half exists. In the explicit formula the three global square roots of the Kummer coordinates may be given either relative sign independently, adjusting their common sign for the required product. Each relative sign toggles one of $i,j$. The single dyadic place is essential here.

Compute compatible real signs for $x,y$ by (1) and for $x+y$ by addition. Inconsistency suffices. Otherwise for any one of the three digits, find two embeddings congruent modulo $h$ where its root is least but the recorded signs differ. The unknown common sign on that residue class cannot fix the discrepancy. This gives exclusion. The tests require exclusion in every row, allowing a different quartet per row.

## 6. Reproduction and a worked example

Use Python 3.10 or later with SymPy. Run `python3 audit_composite_half.py` and compare with [the output](composite_half.txt). The [first implementation](audit_composite_half.py) works modulo the binary cyclotomic polynomial, solving the binary equations in the normal basis $\eta_{2^i}$ used in [joint signs](joint-signs.md#2-reading-a-character-at-two). It uses
$$
 L(E_v(\zeta_t))=\frac1{1+\zeta_t}+\frac1{1+\zeta_t^v},\qquad
 S_i(E_v)=\lfloor v|2^i|_t/t\rfloor\bmod2 .
$$
The code retains an independent subset of sign rows with their corresponding digits. Discarding an equation can only weaken the necessary conditions. The digit follows by expanding $\sigma(E_v)/E_v^2$ and the sign by the sine quotient. Also $L(a-b')=b'/(a+b')$ by substitution. The twist digit is $S_*$ at $-1$, $S_*+S_*^2$ at $+1$, and zero elsewhere since $L(1+v)=1/(1+v)$ and $L(1-v)=1+1/(1+v)+1/(1+v)^2$.

Run `python3 verify_composite_half.py` for the [second implementation](verify_composite_half.py). It uses only the quartets and period from the output. It forms the required sign differences using conjugates of $\eta_1,\eta_p,\eta_q$, themselves circular units since $E_{t+2}(\zeta_t^2)=\zeta_t+\zeta_t^{-1}$. It works directly with $\eta_a\eta_b=\eta_{a+b}+\eta_{a-b}$ modulo two, expanding a nonprimitive term by summing the primitive lifts of the nonzero component in the Chinese remainder decomposition. This uses the sum of all nonidentity powers of a primitive prime-order root, which is one in characteristic two. It independently checks the prefix comparison, least-root test and final contradictions using just $x$ where the trace alone does not suffice.

At $655$, $2$ has order 260 modulo signs. The sign rank is 258 and $h=2$. The stride $k=4$ leaves 65 choices. The test for $Q\equiv2\bmod4$ rejects all 261 prefixes. The remaining rows use just two quartets.

| Depth and center | Indices | Contradiction |
|---|---|---|
| $m\ge3$ at $\pm2,\pm1$ | $1,11,14,19$ | $\operatorname{Tr}(R)=1$ |
| $m\ge3$ at infinity | $1,11,14,16$ | 20 of 44 sign bits differ from zero |
| $m=2$ at infinity | $1,11,14,16$ | 26 of 44 |
| $m=2$ at $-1$ | $1,11,14,16$ | 18 of 45 |
| $m=2$ at $+1$ | $1,11,14,16$ | 23 of 43 |

These counts use the first implementation's choice of signs for $x$ on the even embeddings where zero is least. Complementing all those bits preserves the contradiction. In the output the first boolean selects shallow depth, zero in the center column denotes infinity, and a four-entry result gives root number, residue class, number of negative signs and total selected.

**Limits.** Both computations check finite inputs to the proof. They do not independently establish the number-field lemmas, prove the criterion always succeeds, or certify a new range of consecutive indices. No Lean verification or claim of priority is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments, checks and writing.
