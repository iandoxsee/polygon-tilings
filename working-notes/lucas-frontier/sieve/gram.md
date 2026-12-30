# Letting the four traces move

**Proof draft.** At a finite center of the dyadic descent the four branch values become reciprocals. If every quartet survived, an entire matrix of trace products would have to be nearly zero or nearly the identity. The first option contradicts its rank. The second contradicts two explicit overlaps of ordinary intervals.

## Statement

Use the [Lucas, field and digit conventions](half.md#the-field-and-the-initial-test). Fix a prime $p\ge17$ and write $d=(p-1)/2$. Assume two is inert in $K=\mathbb Q(\zeta_p+\zeta_p^{-1})$ and the $d$ real circular unit generators have full binary rank under $L$. As in [the one-unit argument](one-unit.md#5-when-the-unit-condition-follows-symbolically), both assumptions hold if $d$ is prime and two is primitive modulo $d$.

For coprime nonzero integer coefficients $P,Q$ with distinct roots of nontorsion ratio, a witness is a prime outside $P^2-4Q$ first dividing $U_n$ at $n$ and having odd valuation there. Under the hypotheses on $p$ we obtain the following conclusions for either sign of the discriminant at $n=2^a p^b$, $a\ge0$, $b\ge1$.

* For **even $P$**, a witness always exists. This removes the [earlier residue restriction](one-unit.md#6-extension-at-the-two-even-centers).
* For **odd $P,Q$**, a witness exists whenever $Q\equiv1,3\pmod8$ or $a\ge2$.

![Two examples of the sign masks at 23.](gram.svg)

This settles the deep cases at both $\pm2$ and $\pm1$ under the stated field hypotheses. The shallow cases require a different constraint.

## 1. What a failure would imply

Set $s=1$ at $p$ and $s=-1$ at $2p$, $z=s(P^2/Q-2)$, $D_i=P^2-2Q-sQ\eta_i$, where $\eta_i=\zeta_p^i+\zeta_p^{-i}$. Work first at these two indices. At a failure the prime-ideal valuations of $D_i$ are even except possibly for a common parity $e$ above $p$. The full digit rank condition gives odd class number and implies that every element of even ideal valuations and digit zero is square, by [the norm and unit argument](half.md#the-field-and-the-initial-test).

For even $P$, set $c=0$ and take $z_0\in\{2,-2\}$ agreeing with $z$ modulo eight. Indeed $z\equiv\pm2\pmod8$. For odd coefficients, take $c=\pm1$ with $c\equiv sQ\pmod4$ and $z_0=-c$. We need $z\equiv z_0\pmod8$. Since $P^2\equiv1\pmod8$, this holds precisely when $Q\equiv1,3\pmod8$.

In both cases $L(D_i)$ agrees with $L(1+c\eta_i)$ up to a constant independent of $i$. For even $P$ use $D_i\equiv-Q(2+s\eta_i)\pmod4$ and the fact that $2+\eta_i$ is square and $2-\eta_i\equiv-(2+\eta_i)\pmod4$. For odd coefficients use $D_i\equiv-(1+c\eta_i)\pmod4$. Since $L(-1)=L(2-\eta_i)=1$, a common sign $\delta$ gives
$$
 D_i=\delta(1+c\eta_i)(2-\eta_i)^e W_i^2,\qquad W_i\in K.
$$
The ratios of $2-\eta_i$ are squares. Consequently every quartet of distinct indices modulo signs yields the [twisted quartic and cubic](half.md#the-curve-and-its-centers). Its center $z_0$ has a point over $K$ and $m=v_2(z-z_0)\ge3$. Equality $z=z_0$ would force a torsion ratio.

Apply the [deep descent](half.md#synchronizing-the-local-choices) separately to every quartet. With a single dyadic place, global signs synchronize automatically. Full digit rank supplies global halves of formal points, so depth $m-1$ drops to one. In $B=\mathcal O_K/2$ put
$$
 A_i=1/(z_0-\eta_i)=
 \begin{cases}1/\eta_i & (t=2,\ z_0=\pm2),\\
 1/(1+\eta_i)& (t=3,\ z_0=\pm1).
 \end{cases}
$$
The [one-digit equations](half.md#the-one-digit-calculation) at the last half require $i_0^2+i_0=(A_a+A_b)(A_f+A_k)$ for any ordered quartet $(a,b,k,f)$. Thus
$$
 \operatorname{Tr}((A_a+A_b)(A_f+A_k))=0.\tag{1}
$$
This is the only local equation used below. It precedes the real-sign obstruction for the half.

## 2. Two descriptions of the matrix

Write $G=\mathbb F_p^\times/\{\pm1\}$, indexing by representatives $1,\ldots,d$. Let
$$
 M_{ij}=\operatorname{Tr}(A_i A_j),\qquad g_m=M_{1m},\qquad D=g_1 .
$$
This is a symmetric matrix invariant under simultaneous multiplication of both indices by $G$. We claim its rank exceeds two.

In fact $A_i=L(V_i)$, with $V_i=\eta_{i/2}$ for $t=2$ (halving modulo $p$) and $V_i=1+\eta_i$ for $t=3$. These follow directly from $\sigma(\eta_i)=\eta_i^2-2$. In the notation of [the circular generator argument](one-unit.md#5-when-the-unit-condition-follows-symbolically), $V_1$ is $E_{p+2}$ or $E_3$ respectively. Choose an odd lift $r$ of a primitive root modulo $p$. In the basis of conjugates of $L(E_r)$, the $A_i$ are translates of a block of $k$ consecutive ones, for $0<k<2d$ such that $r^k\equiv t\pmod p$. Indeed successive conjugates telescope to $E_{r^k}$, and odd lifts agree modulo $2p$. Blocks longer than $d$ wrap cyclically with binary addition.

Differences of neighboring blocks give every translated vector $e_j+e_{j+k}$ in cyclic coordinates. These span dimension $d-\gcd(k,d)$ by summing along each cycle. Now $\gcd(k,d)=d/\operatorname{ord}_G(t)\le d/4$, since $p\ge17$ divides none of $t^j\pm1$ for $j=1,2,3$. Hence the matrix of the $A_i$ has rank at least $3d/4$. Nondegeneracy of the trace pairing gives $\operatorname{rank} M\ge 2(3d/4)-d=d/2>2$.

For the second description, [Hilbert reciprocity for units](one-unit.md#2-the-forced-zero) gives
$$
 M_{ij}=N(V_i)\cdot N(V_j).
$$
Thus $g_m$ is the parity of the intersection of a mask with its dilation by $m$. At the embedding $j$ the two masks for $N(V_1)$ are
$$
 S_2=\{1\le j\le d:j\text{ odd}\},\qquad
 S_3=\{p/3<j\le d\}.
$$
Indeed $\eta_{1/2}$ has value $2(-1)^j\cos(\pi j/p)$ there, and $1+\eta_1$ has value $1+2\cos(2\pi j/p)$.

## 3. Consequences of all quartets surviving

Equation (1) says every rectangle on four distinct indices has zero sum. Hence off the diagonal
$$
 M_{ij}=C+\chi(i)+\chi(j)
$$
for a homomorphism $\chi:G\to\mathbb F_2$. To see this, row $i$ plus row $j$ is constant away from columns $i,j$. These constants add along triples by evaluating at a fourth column. Taking $1$ as basepoint therefore gives $\chi(i)+\chi(j)$, with $\chi(1)=0$. Simultaneous multiplication invariance makes $\chi$ a homomorphism. Subtracting these row and column terms leaves a symmetric matrix constant off the diagonal.

If $C=D$, the entire matrix has rank at most two. Consequently $C=1+D$, and
$$
                  g_m=1+D+\chi(m)\qquad(m\not\equiv\pm1\bmod p).\tag{2}
$$
Inertness says that $2$ generates $G$. In particular $\chi(2)=0$ implies $\chi=0$.

### The even centers, $t=2$

The mask yields $g_4=1$ whenever $D=1$, and $g_8=0$ whenever $D=0$. If $D=1$, (2) requires $g_4=0$ since $4$ is square. If $D=0$, the number $\lceil d/2\rceil$ is even, so $p\equiv1,7\pmod8$. In the first class two is a square modulo $p$, hence $\chi(2)=0$. In the second class $d$ is odd, so again $\chi(2)=0$. Either way (2) forces $g_8=1$, a contradiction. This particular matrix argument does not need inertness.

### The odd centers, $t=3$

Here $g_2=0$ by disjointness, $g_6=D$, and $g_{12}=0$ whenever $D=0$. If $D=1$, (2) gives $\chi(2)=0$, so $\chi=0$ and $g_6=0$, a contradiction. If $D=0$, (2) gives $\chi(2)=\chi(6)=1$, so $\chi(12)=0$, contradicting $g_{12}=0$.

## 4. Checking the four overlap claims

For $t=2$ and $m=4,8$, the folded representative of $mj$ is odd exactly when the nearest multiple of $p$ has odd multiplier. With $o(x)=\lfloor(\lfloor x\rfloor+1)/2\rfloor$ counting positive odds through $x$, this gives
$$
 g_m=\sum_{i=1,5,\ldots,m-3}\left(o((i+2)p/(2m))-o(ip/(2m))\right)\bmod2 .
$$
For $t=3$ and $m=6,12$, count $j$ with $1/3<j/p<1/2$ and fractional part of $mj/p$ in $(1/3,2/3)$. This gives
$$
 g_m=\sum_{i=m/3}^{m/2-1}\left(\lfloor(3i+2)p/(3m)\rfloor-\lfloor(3i+1)p/(3m)\rfloor\right)\bmod2 .
$$
Increasing $p$ by $32$ or $72$ respectively preserves all parities, including $D=|S_t|\bmod2$. In the second formula the increments per summand are $4$ or $2$. In the first, the increments per difference are $4$ or $2$ as well. The resulting small tables, with all bit entries listed in increasing order of the residues, are

| Mask | Residues | $D$ | First overlap | Second overlap |
|---|---|---|---|---|
| $S_2$ | odd modulo 32 | `0110011001100110` | `0111111001111110` | `0100010000100010` |
| $S_3$ | coprime to 72 modulo 72 | `011001100110011001100110` | `011001100110011001100110` | `000001100000000001100000` |

Finally [sample](universal.md#why-one-position-gives-an-infinite-family) with stride $n/(\gcd(n,2)p)$. When $P$ is even, the companion trace at every positive stride remains even. For odd coefficients the companion trace is even exactly at multiples of three by its recurrence modulo two. The stride is coprime to three. The sampled second coefficient is $Q$ to that stride, which is $1\bmod8$ at even stride and retains its residue otherwise. This proves the claimed index families.

## 5. Where this argument stops

The obstruction at $t=3$ really can disappear when two splits. At $p=17$, the eight values of $g_m$ are $1,0,1,0,1,1,1,0$. Off the diagonal these are precisely the nonsquare indicator modulo 17. This is a homomorphism on $G$, so every disjoint rectangle has sum zero. This concerns the obstruction alone. It says nothing about a failure of the Lucas conclusion at 17.

There is a stronger limitation for the [shallow case](half.md#shallow-case-m2), even under inertness. Write $S=A_a+A_b+A_f+A_k$ and take $b_0^2+b_0=S$, with $1+b_0\ne0$. Here the local equation replaces the right hand side of (1) inside the trace by its quotient by $(1+b_0)^2$. Its trace is **always zero**. Indeed all the $A_i$ have the same trace, so in the residue field we can take $l^2+l=A_a+A_b$. Then $n=l+b_0$ satisfies $n^2+n=A_f+A_k$ and
$$
 \left(\frac{ln}{1+b_0}\right)^2+\frac{ln}{1+b_0}
 =\frac{(A_a+A_b)(A_f+A_k)}{(1+b_0)^2}.
$$
Likewise $S$ itself has zero trace, so the equation for $b_0$ is soluble. If $S=0$, one may take $b_0=0$ for this identity alone. Thus a shallow proof needs information beyond these trace equations, for example the signs of Kummer coordinates of a half.

Run `python3 audit_gram.py` for the residue checks and a separate calculation with actual reciprocals. These checks do not verify the earlier global descent. [Lean](orbit-lean.md) verifies the off-diagonal character reduction in §3. The remaining steps are outside that check. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
