# Squared weights twice an odd rational unit

**Proposed theorem for independent review.** Take $x>0$ with $y=x^2=2w$ where $w$ is a ratio of odd integers. For rational positions $0<u<1/2$, all finite subset products of $c_x(u)=\exp(\operatorname{arsinh}(x\cos \pi u))$ are distinct. Thus the [domino recurrence](weights.md) has full order at **every width**. This includes $x=\sqrt 2$ and $x=\sqrt{2/3}$. For [grid trees](grid-trees.md#weighted-trees) the corresponding transverse conductance is $y$.

~~~text
Width 13    squared weight         order
                 1                  112
                 2                  128     this note
                 4                  128     companion proof
~~~

This complements the [case of four times an odd ratio](local-two.md). The two arguments use different square classes. We used Astra extensively. The local argument and the final [exact computation](local-two-more.py) both need independent review.

## 1. What a shortest relation forces

Suppose a nonempty shortest signed product of distinct factors equals one. It has at least four positions by monotonicity, positivity of the logarithms and the [three-factor classification](three-factors.md). Write

$$
z_i=\exp(2\pi i u_i),\quad U_i=2+z_i+z_i^{-1},\quad
Y_i=c_x(u_i)^2,\quad Y_i+Y_i^{-1}=2+yU_i .
$$

Let $n$ be the lcm of the orders and $K=\mathbb Q(\zeta_n)$. The discriminant of each reciprocal quadratic divided by $(yU_i)^2$ is

$$
D_i=1+2/(wU_i).
$$

All $D_i$ have the same square class in $K$. Indeed an automorphism over $K$ inverts some of the $Y_i$ and fixes the rest. The inverted terms alone would give a relation, by positivity and division of the two products. Thus all signs change together or none do. The ratios of square roots are fixed.

Write $n=2^k v$, $v$ odd, and $z_i=r_i\epsilon^{s_i}$ with $r_i$ of odd order and $\epsilon$ a primitive $2^k$th root. Work at any prime above 2. The odd roots reduce injectively to the residue field $F$. If $k\le1$ the field is unramified there. Every $U_i$ is a unit, since $r_i\ne1$. A square congruent to 1 modulo 2 must be 1 modulo 4, by reducing its square root first. Applied to $D_i/D_j$ this gives the same residue for every $r_i+r_i^{-1}$. Up to inversion there are at most two positions, allowing the two signs.

For $k\ge2$ put $\pi=\epsilon-1$ and $e=2^{k-1}$. The valuation of 2 is $e$ with $\pi$ a uniformizer, and the ring modulo 2 is $F[\pi]/(\pi^e)$, as in the [companion proof](local-two.md#2-when-the-lcm-is-divisible-by-four). Call odd $s_i$ top and even $s_i$ lower. At least one top occurs. A position is called pure if $r_i=1$, mixed otherwise, including odd orders in the latter convention. Order four is set aside temporarily since $D_i$ is then the rational number $1+1/w$.

## 2. At least eight in the 2-part

Let $k\ge3$. In this section both positions under comparison have order different from four. Put $h_i=v_\pi(1+z_i)$. This is zero at mixed positions and $2^{v_2(s_i)}$ at pure ones, by total ramification. In particular $h_i\le e/4$. We have $v_\pi(U_i)=2h_i$ and every $D_i$ is a unit.

Take $i$ top. If the other position $j$ is also top and exactly one is pure, use $i$ for that pure position. Put $h=\max(h_i,h_j)$, and choose $H=1+z_l$ at a position attaining this maximum, or $H=1$ when $h=0$. Write $C^2=D_i/D_j$. Since $v_\pi(C^2-1)\ge e-2h$, we have $v_\pi(C-1)\ge e/2-h$ by expanding about one. Set $I=\epsilon^{e/2}$ and $B=H(C-1)/(1-I)$, which is integral. Then

$$
H^2(1/U_i-1/U_j)=wD_j\left(-I B^2+H^2(C-1)\right).
$$

Reduce modulo $\pi^L$ where $L=e/2$ for $h=0,1$ and $L=e/2+h$ otherwise. This even $L$ is at most $e$. Apply the derivation $\delta=\epsilon\,d/d\epsilon$ on $F[\pi]/(\pi^L)$. The right side has derivative zero. Indeed the last summand vanishes, $I$ and squares have derivative zero, and $D_j$ either belongs to the lower field (whose integral elements reduce to polynomials in $\epsilon^2$) or is top and congruent to 1 modulo $\pi^L$. For a pure top $j$ in this comparison $e-2\ge e/2=L$.

Here are the consequences for the left side.

* Two mixed positions give $\delta(1/U_i)=1/U_i$ for a top and zero for a lower. Thus both are top and $U_i=U_j$ modulo $\pi^{e/2}$.
* A pure top $i$ and mixed $j$ give first term $z_i$ with derivative a unit. The derivative of $H^2/U_j$ vanishes at $\pi=0$. This is impossible.
* For a pure lower $j$ we have $H=1+z_j$. The second term is $z_j$, of derivative zero. The first is $z_i(H/(1+z_i))^2$ and its derivative equals itself. Its valuation $2h-2h_i$ is less than $L$, again impossible.
* For two pure tops take $H=1+z_i$. Differentiating gives $z_i(1-U_i/U_j)=0$ modulo $\pi^{e/2}$, since $U_i/U_j$ is a square times $z_j/z_i$ and the exponent difference is even. Thus $v_\pi(U_i-U_j)\ge e/2+2$.

In particular no lower position except order four can occur. Every top lies, up to inversion, among four rotations $z,\ Iz,\ -z,\ -Iz$ of one root. For mixed tops compare the coefficients of $\epsilon^s$ in $F[\pi]/(\pi^{e/2})$ using the basis of powers with $0\le s<e/2$. The two slots $\pm s_i$ identify the odd part and exponent up to simultaneous inversion, with four lifts modulo $2e$. If $e/2=2$ there is one slot and the trace determines the odd part up to inversion, which gives the same bound. For pure tops factor the difference of the traces. Its valuation is the sum of the valuations of $1-\epsilon^{s_i-s_j}$ and $1-\epsilon^{s_i+s_j}$. One is exactly two and the other must be at least $e/2$. This forces $s_i=\pm s_j$ modulo $e/2$.

Without order four, four distinct positions from such rotations cannot yield a relation. Their logarithms are $g(\pm a),g(\pm b)$ for $0\le b<a<1$ where $g(t)=\operatorname{arsinh}(x\sqrt{(1+t)/2})$. This function is increasing and strictly concave. The outer pair sums to less than the inner pair, excluding the only possible pairing by size. Even the outer pair sums to more than $g(-1)+g(1)=g(1)$, so the inner pair alone beats the largest term, excluding three against one.

With order four, every conjugate of each top shares its class because the reference class is rational. The same comparisons therefore give at most four positions in its entire orbit modulo inversion. For pure tops $2^{k-2}\le4$, leaving orders 8 and 16. For mixed tops the odd part has order three, since all odd parts must agree up to inversion. Also $k=3$, because varying the odd exponent of $\epsilon$ while fixing the odd root must preserve that exponent modulo $e/2$. This leaves order 24. Order 8 supplies only two tops. Orders 16 and 24 with order four enter the final test.

## 3. Exactly four in the 2-part

Now $k=2$, $\epsilon^2=-1$, $\pi^2=-2\epsilon$. For each mixed position put $A_i=\bar r_i+\bar r_i^{-1}$ in $F$ and $f_i=1/A_i$. For two such positions a square root of $D_i/D_j$ has the form $1+\pi C$ with residue $c$ for $C$. Modulo 2 we have

$$
(D_i/D_j-1)/2=\pi C-\epsilon C^2=c^2+(c+c^2)\pi .
$$

On the other hand this equals $f_i+f_j+(b_i f_i+b_j f_j)\pi$ where $b_i,b_j$ indicate top positions. Comparing coefficients gives three rules.

1. Two mixed tops have equal $f$ and supply at most two positions in total.
2. Two lower positions have $f_i+f_j$ in $\{0,1\}$.
3. A mixed top $i$ and a lower $j$ satisfy $f_i=f_j+f_j^2$.

If there is no mixed top, order four occurs. Each lower can be compared with its conjugate squaring the odd root and fixing $\epsilon$. Thus $f+f^2\in\{0,1\}$. The possibility $f=1$ gives order three for the odd part. The other two nonzero possibilities give order five, by multiplying $A^2+A+1=0$ by $\bar r^2$. These groups cannot mix by rule 2. Order three gives only two lower positions, leaving the order-five group for testing.

If a mixed top and order four occur together, all conjugates of the top share the class. Rule 1 forces odd part of order three. Whenever a mixed top occurs a lower position is necessary to reach four terms. To classify the possible lowers, rule 3 at **all** primes over 2 implies the following identity modulo 2 in the odd cyclotomic ring, since 2 is unramified there.

$$
(r_i+r_i^{-1})(1+r_j+r_j^{-1})+r_j^2+r_j^{-2}=0 .
$$

Group these eight roots by equal 105th powers. Each group vanishes separately by the [cyclotomic power basis argument](five-weights.md#5-multiples-of-four) applied to odd orders. Explicitly, at $p^a$ only the complete $p$ slots spaced by $p^{a-1}$ have a dependency over the ring for the coprime part. For $p>8$ a slot must be empty, so all slots vanish separately. For smaller odd primes the roots remaining together can differ by a $p$th root. Applying this in each component gives the claim.

In additive notation let $t,u$ represent $r_i^{105},r_j^{105}$. The slots are $\pm t,\pm(t+u),\pm(t-u),\pm2u$. If $u=0$ then $t=0$ since the last pair alone cannot vanish. Otherwise $2u$ cannot be a singleton, forcing $t=\pm u,\pm2u,\pm3u$. If the order of $u$ exceeds seven, choose the sign of $t$ positive in that list. Respectively the slots $u,3u,3u$ are singletons. Thus both odd orders divide $105o$ for some $o=1,3,5,7$.

The first part of the checker tests these four moduli by polynomial division modulo 2. After simultaneous conjugation and individual inversion the possibilities for the odd roots, written as fractions of one turn, are

| Top | Lower possibilities |
|---|---|
| $1/7$ | $2/7$ |
| $1/5$ | $2/15,7/15$ |
| $1/3$ | $1/5,2/5$ |

For a top odd fraction $a$ allow both $1/4\pm a$ up to inversion. For a lower fraction $b$ allow $b$ and $1/2-b$. Only the last row can also include order four.

## 4. Exact polynomial test

The following lists contain every remaining case. Entries are numerators over the indicated denominator. All subsets of size at least four are tested up to conjugation and inversion.

| Denominator | Numerators | Tests |
|---:|---|---:|
| 24 | 1, 5, 7, 11, 6 | 3 |
| 16 | 1, 3, 5, 7, 4 | 3 |
| 20 | 4, 8, 2, 6, 5 | 4 |
| 28 | 3, 11, 8, 6 | 1 |
| 60 | 3, 27, 8, 28, 22, 2 | 11 |
| 60 | 5, 25, 12, 24, 6, 18, 15 | 30 |

Use the trace $T(q)=q+q^{-1}$. If $X=T(q)$, $c=T(Y)$ and $t=T(qY)$, then

$$
X^2-ctX+c^2+t^2-4=0.
$$

Start with $P(X)=X-(2+yU_1)$. For each next factor except the last, reduce $P(X)$ modulo this quadratic to $AX+B$ with $c=2+yU_i$. The new polynomial for the product trace is $A^2(c^2+t^2-4)+ABct+B^2$, the product of the remainders at both roots. Both inversion choices are allowed. For a relation the product before the last factor has the same trace as the last, so substitute that trace at the final step.

This computation takes place over the integer polynomial ring in $y$ with cyclotomic coefficients. A rational solution must annihilate every coordinate in the cyclotomic power basis. Run

~~~sh
python3 dominoes/local-two-more.py
~~~

With SymPy and assertions enabled, all 52 coordinate gcds are nonzero and have no positive rational root. The largest degree is 70. This excludes the remaining cases and completes the proposed proof. The test uses the squared weight as an indeterminate throughout.
