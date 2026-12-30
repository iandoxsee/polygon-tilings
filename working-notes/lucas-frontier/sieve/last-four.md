# Four remaining indices from a single quartet

**Computer-assisted theorem draft for independent review.** Fix coprime nonzero integers $P,Q$ with distinct roots $\alpha,\beta$ of $X^2-PX+Q$ and $\alpha/\beta$ of infinite order. In
$$U_0=0,\qquad U_1=1,\qquad U_{n+2}=P U_{n+1}-Q U_n,$$
a witness at $n$ is a prime outside $P^2-4Q$ first dividing at $n$ and occurring there to odd order.

**Claim.** Every such sequence has a witness at **45, 75, 90 and 150**. Together with [the base at 60](forty-sixty.md), this gives every $2^a3^b5^c>30$ with $a\ge0$ and $b,c\ge1$. Conditional on the earlier base results, the [index reduction](index-reduction.md) now leaves exactly the squarefree assertion above 30.

![Sampling from four bases covers all positive exponents with at least one repeated odd prime](last-four.svg)

The earlier [composite calculation](composite-halves.md) used squarefree conductors. At 45 and 75 the repeated prime makes the ramification different, but gives a simplifying feature. There is just one prime ideal above each of 3 and 5 in the real cyclotomic field. Every conjugate therefore has the same valuations at both places. Ratios remove them simultaneously. Only one additional issue remains. At 45 we must allow two independent valuation parities on the elliptic curve.

## 1. A stronger rational statement

For $N=45$ or $75$ put $\zeta=\exp(2\pi i/N)$, $\eta_i=\zeta^i+\zeta^{-i}$, $K=\mathbb Q(\eta_1)$, and let $J$ be the units modulo $N$ up to sign, represented in $(0,N/2)$. Write $d=|J|$, respectively 12 or 20. For coprime integers $A,B$ with $B>0$, put
$$
 D_i=A-B\eta_i,\qquad F_N(A,B)=\prod_{i\in J}D_i.
$$
We claim
$$
 \left(\forall \ell\text{ prime},\ \ell\notin\{3,5\}\Longrightarrow v_\ell(F_N(A,B))\text{ even}\right)
 \quad\Longleftrightarrow\quad A/B\in\{-2,-1,0,1,2\}. \tag{1}
$$
The five values give $F_N(A,1)=1$ except for $F_{75}(-1,1)=-5$, by the cyclotomic identity $T^d F_N(T+T^{-1},1)=\Phi_N(T)$.

To see the application, take $z=A/B=s(P^2/Q-2)$ with $s=1$ for index $N$ and $s=-1$ for index $2N$. Pairing inverse roots gives $F_N(A,B)=\Phi_{n}(\alpha,\beta)$ at the respective index $n$, since $d$ is even, $B=|Q|$ and $N$ is odd. No prime of $Q$ divides this factor. Two cannot divide it because a primitive $N$th root in characteristic two has trace neither zero nor one. Every divisor prime outside $2N$ sees a root ratio of exact order $n$ by separability. Hence it avoids the discriminant, first divides at $n$, and has the same valuation in $U_n$ and this factor. Failure would imply the left side of (1). But each integral center on the right would make $\alpha/\beta$ a root of unity.

For larger exponents use [sampling](universal.md#why-one-position-gives-an-infinite-family). When $b\ge2$ use 45 or 90 according to parity, and when $c\ge2$ use 75 or 150. If $b=c=1$ and $n>30$ use 60. Every prime of the stride divides the chosen base. Thus an original order $e$ with $e/\gcd(e,\text{stride})=\text{base}$ must be $n$. A sampled witness avoids the sampled discriminant $(P^2-4Q)U_{\text{stride}}^2$, so division by $U_{\text{stride}}$ preserves its valuation.

## 2. The arithmetic at 2, 3 and 5

The table gives ramification index and residue degree. Each entry accounts for the entire degree.

| $N$ | above 2 | above 3 | above 5 |
|---:|---:|---:|---:|
| 45 | $(1,12)$ | $(6,2)$ | $(4,3)$ |
| 75 | $(1,20)$ | $(2,10)$ | $(20,1)$ |

Indeed two has order $d$ modulo sign at $N$. For $\ell=3,5$, write $N=\ell^e m$ with $\ell\nmid m$. Then $\ell$ has full order $\varphi(m)$ modulo $m$ in each of the four cases. Thus there is one place in the full field, with ramification index $\varphi(\ell^e)$ and residue degree $\varphi(m)$. Conjugation acts nontrivially on the $m$th roots on reduction, so passage to the real field halves the residue degree. The [supplementary GP check](last_four.gp) also verifies the local data.

Suppose the left side of (1) holds. Any prime dividing $F_N$ avoids $B$ and fixes $\eta_1=A/B$ on reduction at a prime dividing $D_1$. The integral generator of the full ring of integers of $K$ is $\eta_1$, so exactly one degree-one place can divide $D_1$ above this prime. Consequently $D_1$ has even valuations outside 3 and 5. At the two exceptional places every Galois automorphism preserves the valuation. We conclude
$$
 D_i/D_1\ \text{has even valuations everywhere for all }i\in J.
$$

Use the [digit and sign maps](half.md#the-field-and-the-initial-test) $L(v)=(\sigma v-v^2)/(2v^2)\bmod2$, $\sigma(\zeta)=\zeta^2$, and $N_-(v)$ recording negative real signs. At two strip off even powers of two before using $L$. The maps are additive on products and vanish on squares. Use these real circular units:

* $-1$ and $2-\eta_1$.
* $1+\sum_{j=1}^{(r-1)/2}\eta_{jN/f}$ for $f\mid N,\ 1<r<f$ odd and coprime to $f$.
* $\eta_{(N/15+1)/2}-\eta_{(N/15-1)/2}$.

The middle entries are sine quotients. The last is a product of two root differences up to a root of unity, of orders 15 and $N$. Both are units since neither order is a prime power. The joint digit and sign ranks are $12,20$, whereas either map alone has ranks $11,19$. Thus the units span all unit square classes by Dirichlet's theorem. By Sinnott's circular unit index formula the index is divisible by the real class number, which is therefore odd. It follows that every element of even valuations is a unit times a square, and the pair of maps distinguishes its square class.

## 3. The twist and the rational centers

For each row take the stated twist factors and a center $z_0$. The parameter $h$ equals $z-z_0$ for finite centers and $1/z$ at infinity. The last columns count the possible prefix lengths from the test below.

| Code | Input | $\lambda_i$ | Center | 45 | 75 |
|---:|---|---|---|---|---|
| 2 | $4\mid B$ | 1 | $\infty$ | 0, 12 | 0, 20 |
| 0 | $A\equiv2\bmod4$ | 1 | matching $\pm2\bmod8$ | 0, 12 | 0, 20 |
| 1 | odd $A,B$, $-B/A\equiv1\bmod4$ | $1+\eta_i$ | $-1$ | 8 | 13 |
| $-1$ | odd $A,B$, $-B/A\equiv-1\bmod4$ | $1-\eta_i$ | 1 | 4 | 6 |
| 3 | $4\mid A$ | $\eta_i$ | 0 | 6 | 10 |
| — | $B\equiv2\bmod4$ | 1 | excluded | none | none |

The factors are units except possibly at 3 or 5 by the cyclotomic factorizations of $1\pm\eta_i$ and $\eta_i$. For $1+\eta_i$ use $(1-\zeta^{3i})/(1-\zeta^i)$ up to a root of unity. The order of $\zeta^{3i}$ is 15 at 45, and 25 at 75. Thus at 75 this factor has valuation one over 5.

For all but the excluded row $L(D_i/\lambda_i)$ is constant in $i$, by reduction modulo four. In code 0 use that $2+\eta_i$ is a square and $2-\eta_i$ is its negative modulo four. For the excluded row the digit of $D_i/D_1$ is $\eta_i^2+\eta_1^2$ modulo two. Try all prefix lengths $0,\ldots,d$ for the negative signs of $D_1$ in decreasing order of traces. Complementation gives the same ratios, so this also treats suffixes. For each prefix permute by $i$ to obtain the signs of $D_i$. Discard the prefix unless the pair of maps on
$$ V_i=D_i\lambda_1/(D_1\lambda_i) $$
belongs to the unit span for every $i$. This is necessary since each $V_i$ has even valuations, including at the two exceptional places.

Put $(a,b,k,f)=(\eta_1,\eta_2,\eta_4,\eta_7)$ and $u=\prod_{i=1,2,4,7}\lambda_i$. For every surviving prefix the product of the four $V_i$ has zero signs as well as zero digit, so it is square. Hence
$$ Z^2=u(z-a)(z-b)(z-k)(z-f) $$
has a $K$-point. It also has a point at the stated center, by the definition of the twist, the squares $2+\eta_i$ and the square ratios $(2-\eta_i)/(2-\eta_1)$.


## 4. Descent with two extra parity columns

Use the [same cubic transformation](half.md#the-curve-and-its-centers)
$$
 Y^2=X(X-r)(X-t),\quad r=u(a-b)(f-k),\quad t=u(a-k)(f-b).
$$
The next table records the valuations of $(r,t,r-t)$ **before** adding the common valuation of $u$. That common shift is zero except for code 1 at 75, where it is four over 5.

| $N$ | Over 3 | Over 5 |
|---:|---|---|
| 45 | $(0,2,0)$ | $(0,1,0)$ |
| 75 | $(0,0,0)$ | $(2,2,2)$ |

For this calculation factor $\eta_i-\eta_j$ into root differences with exponents $i-j,i+j$. With $N=\ell^e m$ as before, an exponent $v$ contributes exactly when $m\mid v$, and then contributes $\ell^{v_\ell(v)}$, since $N\nmid v$. At 45 the two pairs in $t$ have sums 5 and 9 and differences of absolute values 3 and 5, respectively. This accounts for both nonzero entries.

At 75 we may remove the common even root valuation by scaling $X$ by a square and $Y$ by the corresponding cube. Hence the [usual Kummer coordinates](half.md#the-curve-and-its-centers) $X,X-r,X-t$ have even valuations everywhere. At 45, over 3 and 5 only $X$ and $X-t$ can have odd valuations, and only simultaneously. Indeed if $X$ has negative valuation all three are equal in valuation and their product is square. For integral $X$ the only roots which coincide on reduction are 0 and $t$. Use the product of the other two coordinates at a zero and ones at infinity. Generators of the two exceptional prime ideals at 45 are
$$ \theta_3=\eta_2-\eta_3,\qquad \theta_5=\eta_4-\eta_5 $$
by the same difference formula. Thus for the first two coordinates the allowable square classes at 45 have representatives
$$ (V\theta_3^i\theta_5^j,W),\qquad i,j\in\{0,1\}, $$
where $V,W$ are products of the units of §2. At 75 omit both extra factors.

To test these classes record both digits and the sign of the coordinate at the smallest root at each embedding. There the coordinate must be positive by the real cubic equation. The matrix on the allowed classes has full column rank after taking an independent unit basis, **26 at 45 and 40 at 75**, at each twist. Therefore zero digits of a point imply all three classes are square, making the point twice a global point.

Here is a precise account of the remaining tests, which use [the one-digit calculation](half.md#the-one-digit-calculation). If $z$ is not already a claimed center then $m=v_2(h)\ge2$, and code 0 has $m\ge3$. Write
$$ A_v=1/(z_0-v)\bmod2 $$
for finite centers and $A_v=v\bmod2$ at infinity. Set
$$
 S=\sum A_v,\qquad R=(A_a+A_b)(A_f+A_k),\quad T=(A_a+A_k)(A_f+A_b).
$$
When $m\ge3$, choose the sign of the point above $z$ so that the ordinate ratio with the center on the cubic is one modulo four. There is only one place above two. Subtracting the center gives a nonzero formal point of depth $m-1$ by the [slope calculation](half.md#synchronizing-the-local-choices). Every such point has zero digits and hence has a global half. Above depth one choose signs of the three square roots so the half remains formal, lowering the depth by one and preserving the leading digit. At depth one the required pair in the halving calculation is exactly $(R,T)$. At $m=2$ use instead $(R,T)/(1+j)^2$ for $j^2+j=S$. The program checks $S\ne0$ in every applicable case.

For either resulting pair, still denoted $R,T$, solve $x^2+x=R,\ y^2+y=T$ over the residue field. A missing root excludes the point. Otherwise every prospective half requires the following digits together with zero forbidden signs in the column span above:
$$
 R+T+x^2L(r)+y^2L(t),\qquad
 T+x^2(1+L(r))+(x+y)^2(1+L(r-t)).
$$
The table gives the calculation at all depths. **Local** means a root is missing. **Signs** means no compatible global classes for either digit choice.

| Code | 45 deep | 45 shallow | 75 deep | 75 shallow |
|---:|---|---|---|---|
| 2 | Local | Signs | Signs | Signs |
| 0 | Local | — | Local | — |
| 1 | Local | Signs | Local | Signs |
| $-1$ | Local | Signs | Local | Signs |
| 3 | Local | Signs | Local | Signs |

This excludes every noncentral rational parameter and proves (1), subject to checking the finite calculations and the cited descent.

## Verification

The [first implementation](last_four.py) uses the trace power basis and checks every solution of the binary quadratics. The [second implementation](audit_last_four.py) works modulo the full cyclotomic polynomial in characteristic two, evaluates digits directly on signed monomials and uses an independent linear elimination. In the latter the two choices of an Artin–Schreier root differ by one, accounted for by adjoining both constant-choice columns, whose addition leaves the rank unchanged. The choice of $j$ can also be reversed by the global sign of the point. The programs share the paper argument and the quartet but no code imports. Run from the containing directory with Python 3.10 or later.

```bash
python3 last_four.py
python3 audit_last_four.py
gp -s 256M -fq last_four.gp
```

See [recorded output](last-four.txt). The GP run is supplemental. For the circular unit index see W. Sinnott, *On the Stickelberger ideal and the circular units of a cyclotomic field*, Annals of Mathematics **108** (1978), 107–134. See [the earlier descent](half.md) for the elliptic-curve and formal-group references. This is a proof draft requiring external review. It does not prove the infinite squarefree assertion or supply a Lean proof of the arithmetic. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, checks and writing.
