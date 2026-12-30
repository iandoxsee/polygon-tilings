# A partial obstruction at the shallow center plus one

**Proof draft with finite checks.** Let $p\ge13$ be prime, $K=\mathbb Q(\zeta_p+\zeta_p^{-1})$, $\eta_i=\zeta_p^i+\zeta_p^{-i}$. Suppose $p$ is congruent modulo 144 to one of
$$
             \pm5,\ \pm11,\ \pm13,\ \pm17,\ \pm19,\ \pm25,\ \pm29,\
             \pm37,\ \pm41,\ \pm49,\ \pm65,\ \pm71 .
$$
Then for rational $z$ with $v_2(z-1)=2$ the elements $B_i=(z-\eta_i)/(1-\eta_i)$ cannot all represent the same square class. This covers 24 of the 48 invertible residues. The other residues at this center remain open by this argument.

![Residues selected by the two-unit test.](plus.svg)

For [Lucas sequences](half.md) with odd $P,Q$, this treats the complementary index to [the minus-one center](paired.md) when $Q\equiv5,7\bmod8$. With full circular unit digit rank it gives a witness at $2p$ for $Q\equiv5$ and at $p$ for $Q\equiv7$ modulo eight. Indeed $z=s(P^2/Q-2)$ with $s=-1,+1$ respectively has $z\equiv5\bmod8$. At failure all ratios $B_i/B_1$ have even valuations and digit zero as in the other center. Only this implication needs a rank assumption.

## 1. Two real sign tests

Suppose all ratios are squares. Use $a,b,c,f$ for traces of indices $1,2,3,6$ and the [quartic construction](half.md#the-curve-and-its-centers) with twist $u=\prod_{w=a,b,c,f}(1-w)$ and center $1$. The Kummer ratios are $B_i/B_6$ for $i=1,2,3$, so the difference of the two points has a global half $H$ as in [the paired argument](paired.md#1-paired-conjugates-fix-the-ordinate-sign).

For positive $j$ use the circular unit $E_j$ of odd index $j$ if odd, $j+p$ if even. Take products $W_1,W_2$ of these units over the respective lists
$$
                  (2,3,5,7,8,10,16),\qquad(4,8,12,16).
$$
Both contain evenly many even indices. At an embedding $x=i/p\in(0,1/2)$ their negative sign bits are therefore the sums of $\lfloor jx\rfloor$ over these lists modulo two. The extra signs from adding $p$ cancel.

For the roots $0,r=u(a-b)(f-c),t=u(a-c)(f-b)$, the pair of bits is either zero or $(1,0),(0,1),(1,1)$ when the smallest root is $0,r,t$ respectively. This is a short interval check in [the audit](audit_plus.py). Split at multiples of $1/h$ for $h\in\{1,\ldots,16,18,36\}$ and test the midpoint of each of the 49 intervals. All signs are constant inside, since the twists use denominators $6i$ and the differences use sums or differences of the indices. No denominator of an actual sign change is divisible by $p$. Extra subdivisions such as the ones at thirteenths can be ignored by continuity when $p=13$. The order of cosines is read off from distance to the nearest integer. Thus at real places the joint Hilbert pairing against the first two Kummer coordinates of $H$ vanishes, by positivity at the smallest root and the square product.

## 2. The trace

Put $x=\eta_1\bmod2$ now, $A_i=1/(1+\eta_i)$ modulo two, and
$$
 S=A_1+A_2+A_3+A_6,\quad R=(A_1+A_2)(A_6+A_3),\quad T=(A_1+A_3)(A_6+A_2).
$$
Write hexadecimal polynomials with bit $j$ the coefficient of $x^j$. Then $S=\mathtt{a8}/\mathtt{151}$ is a unit. For $\lambda=L(W_1),\nu=L(W_2)$ and $D_r=L(r),D_t=L(t),D_s=L(r-t)$, set
$$
 g=\mathtt{ddd}/\mathtt{1510},\qquad h=\mathtt{13a9}/\mathtt{2ec0},
 \qquad Y=\mathtt{f6}/\mathtt{1510}.
$$
The possible poles and zeros of $S$, and the denominators just displayed, involve only $x,x+1,x^2+x+1,x^3+x+1$, corresponding to roots of unity of orders $1,3,5,9$. The three identities
$$
\begin{aligned}
 g^2+g&=D_r\lambda+(D_r+D_s)\nu,\\
 h^2+h&=D_t\lambda+(1+D_s)\nu,\\
 Y^2+SY&=(\lambda+g)R+(\lambda+\nu+h)T
\end{aligned}
$$
hold in $\mathbb F_2(x)$ by clearing denominators. The audit checks them using $L(u)=S+S^2$, the usual difference digits, and
$$
               L(E_j)=(\eta_1+\cdots+\eta_{j-1})/\eta_j .
$$
For odd $j$ this follows by multiplying both terms of the [sine quotient digit formula](half.md#reproduction-and-limits) by $\eta_{j/2}$. It extends by doubling since $E_{2j}=E_j\eta_{j/2}$ and the displayed right side increases by $1/\eta_j$ under doubling, by the trace product formula.

The [one-digit calculation](half.md#the-one-digit-calculation) and Hilbert reciprocity now give zero trace for $\lambda L(X(H))+\nu L(X(H)-r)$. The first two identities eliminate the two local square-root choices and the last eliminates the ordinate choice, exactly as in [the shallow calculation](shallow.md#2-eliminate-the-unknown-binary-choices). The result is $\operatorname{Tr} Y=0$. Here $S$ being a unit ensures both possible local denominators are units.

## 3. Why the modulus is 144

Use the [logarithmic derivative remainder](one-unit.md#6-extension-at-the-two-even-centers) with numerator $\mathtt{f6}$ and denominator $B=\mathtt{1510}$. The trace is the coefficient of degree $\deg B-1$ in the remainder of $\mathtt{f6}\cdot\psi'_p/\psi_p$ modulo $B$, where $\psi_p=1+\sum_{i=1}^{(p-1)/2}\eta_i$. The denominator $B$ is square, so reduction modulo $B$ commutes with differentiation. The trace recurrence modulo $B$ returns to its initial pair after 72 steps with zero sum over that period. Consequently the trace depends only on $p\bmod144$. The audit checks this period and finds trace one precisely in the listed invertible residues. This is the desired contradiction.

## 4. Putting the centers together

**Corollary of the drafts.** Let $p\ge29$ be a prime in the listed residue classes. Assume that two is inert in the maximal real cyclotomic field of conductor $p$ and that the circular units have full digit rank. For every admissible Lucas sequence with coprime nonzero integer coefficients, distinct roots and nontorsion root ratio, a witness exists at **every** $2^a p^b$, $a\ge0,b\ge1$.

Here are all the dependencies. At bases $p,2p$ take $s=1,-1$ respectively and $z=s(P^2/Q-2)$.

| Input | Reason |
|---|---|
| $P$ even | [Moving quartets](gram.md) at the even centers |
| $P,Q$ odd and $Q\equiv1,3\bmod8$ | [Moving quartets](gram.md) at the odd centers |
| $P,Q$ odd and $Q\equiv5,7\bmod8$ | $z\equiv3,5\bmod8$ in some order, handled by [paired conjugates](paired.md) and this note |
| $8\mid Q$ | [One-unit proof](one-unit.md) |
| $4\parallel Q$ | [Shallow infinity](shallow.md) |
| $Q\equiv2\bmod4$ | [Seven tests](seven.md) for nonreal roots and [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) for real roots |

The [sampling lemma](index-reduction.md) now applies for every exponent. It is essential that the table covers the **sampled coefficients** whatever their parities become.

For example take $p=587$, which is $11\bmod144$. Both $587$ and $d=293$ are prime. Two generates the multiplicative group modulo $d$ since $292=4\cdot73$, $2^{146}\equiv-1$ and $2^4\equiv16$ modulo $293$. The [symbolic unit criterion](one-unit.md#5-when-the-unit-condition-follows-symbolically) therefore supplies both field hypotheses. No search over coefficients or unit rank computation at this conductor is needed. The criterion has no upper bound on $p$. It does not prove there are infinitely many primes satisfying its hypotheses.

Run `python3 audit_plus.py` alongside the earlier audit of the one-unit proof. This calculation has no Lean certification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
