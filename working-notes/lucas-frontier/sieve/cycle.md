# A global choice of square-root signs

**Proof draft.** Write $K=\mathbb Q(\zeta_p+\zeta_p^{-1})$ and $\eta_i=\zeta_p^i+\zeta_p^{-i}$ for a prime $p\ge13$. Suppose
$$
                p\equiv\pm11,\pm13,\pm17,\pm19\pmod{48}.
$$
If $z$ is rational and $v_2(z-1)=2$, the elements $B_i=(z-\eta_i)/(1-\eta_i)$ cannot all represent the same square class in $K$. This ratio obstruction requires neither inertness nor a class-number hypothesis.

Combining with [the other test at plus one](plus.md), only the classes
$$
                \pm1,\pm7,\pm23,\pm43,\pm47,\pm53,\pm55\pmod{144}
$$
remain unexcluded by this pair of tests among the invertible residues. This covers 34 of the 48 classes. The Lucas applications in that note, including its corollary for all coefficients and $p\ge29$ under inertness and full digit rank, extend to these 34 classes with the other hypotheses unchanged.

The proof uses four sums of square roots. Their product has even valuations because a cyclic list of signs changes an even number of times. A unit tests its real sign. At two a Galois identity fixes the root choices at every place at once.

![The values alternate between local maxima and minima in one test interval.](cycle.svg)

## 1. Synchronizing a Frobenius quotient

Let $\mathcal B=\mathcal O_K/2$, $\sigma$ act by doubling indices and $G=\operatorname{Gal}(K/\mathbb Q)$. The following observation works for any nonzero $B\in K$ congruent to one modulo four at two. Suppose that $gB/B$ is square for all $g\in G$. We can choose
$$
 F^2=\sigma B/B,\qquad
 (F-1)/2\equiv (B-1)/4\pmod2
$$
simultaneously at all dyadic places.

Indeed choose a generator $\tau$ of the cyclic group $G$ and $J^2=\tau B/B$. For $g=\tau^k$ take $F_g=\prod_{j=0}^{k-1}\tau^j J$ with $0\le k<|G|$. Then $F_g^2=gB/B$, and
$$
             gF_\sigma/F_\sigma=\sigma F_g/F_g
$$
by concatenating the same two blocks of consecutive conjugates in either order. Write $F_g=1+2h_g$ locally, possible since each residue square is one. With $A=(B-1)/4\bmod2$, reducing the preceding identity modulo four and using $F_g^2=gB/B$ give
$$
 g h_\sigma+h_\sigma=\sigma h_g+h_g=h_g^2+h_g=gA+A\quad\text{in }\mathcal B.
$$
Thus $h_\sigma+A$ is fixed by $G$. The fixed elements are just $\mathbb F_2$, since $G$ permutes the places transitively and each place has Frobenius $\sigma$. Changing the global sign of $F_\sigma$ if necessary proves the claim.

## 2. A cycle with even valuations

Suppose all ratios of the $B_i$ are square. Apply §1 to $B=B_1$. Write $x=\eta_1\bmod2$ and $A_i=1/(1+\eta_i)\bmod2$, so $A=A_1$. Take
$$
 s_1=1,\quad s_2=F,\quad s_4=F\sigma F,\quad s_8=F\sigma F\sigma^2 F.
$$
Then $s_i^2=B_i/B_1$. For $i=2^k$,
$$
 H_i=(s_i-1)/2\bmod2=\sum_{j=0}^{k-1}A^{2^j}.
$$
Consider the four directed edges $(1,2),(2,4),(4,8),(8,1)$ and form
$$
                    V=\frac{1}{16}\prod_{(i,j)}(s_i+s_j),
$$
so $V$ is the product of the four averages. At two each average is a unit since $(H_i+H_j)^2+(H_i+H_j)=A_i+A_j$ is nonzero at every place.

At any odd prime of $K$, rescale the four $s_i$ by a common local factor so the minimum valuation is zero. This preserves valuation parity of $V$. The differences of their squares have one common valuation $e\ge0$ because
$$
 B_i-B_j=(z-1)\frac{\eta_i-\eta_j}{(1-\eta_i)(1-\eta_j)}.
$$
The denominators are units. All the trace differences have valuation one at the prime above $p$ and zero elsewhere by the two root differences in the cyclotomic field. If $e=0$, every sum is a unit. If $e>0$, all four entries are units and reduce to the same value up to sign. An edge sum then has valuation $e$ precisely at a sign change, and zero otherwise. This proves even valuation around the cycle.

## 3. An explicit real sign

As in [the plus-one calculation](plus.md#1-two-real-sign-tests), use $E_j$ of odd lift $p+j$ when $j$ is even. Put $W=E_2 E_4 E_{10} E_{12}$. At embedding $t=l/p$, $0<t<1/2$, its negative sign bit is $\sum_{j=2,4,10,12}\lfloor jt\rfloor\bmod2$ with the sum over the four listed indices. Wherever it is negative, the four numbers
$$
                      \frac1{1-\eta_i},\qquad i=1,2,4,8
$$
alternate between local maxima and local minima along the cycle. The [audit](audit_cycle.py) checks this at the midpoints of all intervals cut out by the sine zeros, poles and equalities. The denominators of these cuts are among $2,4,10,12$, $6i$ and the adjacent sums and absolute differences of indices. None can be divisible by the given $p$.

The $s_i^2$ are obtained by the same affine map of nonzero slope from these four numbers. Thus their maxima and minima still alternate, possibly interchanged. On every edge the sum has the sign of the larger entry in absolute value. Both local maxima therefore supply their signs twice and $V>0$ wherever $W<0$. At odd places $W$ is a unit and $V$ has even valuation. By [Hilbert reciprocity](one-unit.md#2-the-forced-zero),
$$
                     \operatorname{Tr}(L(W)L(V))=0. \tag{1}
$$

## 4. Taking the digit of a sum

For an edge $(i,j)$ set $C=A_i+A_j$ and $D=\eta_j/(\eta_i+\eta_j)+C+C^2$ modulo two. Then
$$
 L((s_i+s_j)/2)= H_i^2+C+(H_i+H_j)^2(D+\delta),\qquad
                  \delta=L((z-1)/4).
$$
Indeed take $l=(1+s_j/s_i)/2$ and $b=l-l^2$. Here $b=(B_i-B_j)/(4B_i)$ is a dyadic unit reducing to $C$, so $l,1-l$ are units too. We have $L(b)=D+\delta$ by the displayed difference formula, $L(B_i)=0$, and $L(1-\eta_i)=1+A_i+A_i^2$. Apply the [digit identity](half.md#the-one-digit-calculation) $L(l)=b+(1-l)^2 L(b)$ and add $L(s_i)=H_i^2$.

The terms in $C$ and $\delta$ cancel around the cycle. With $L(E_j)=(\sum_{k=1}^{j-1}\eta_k)/\eta_j$, substitution gives
$$
                L(W)L(V)=A^5+A^{12}+A^{18}+A^{22}+A^{24}.
$$
The [audit](audit_cycle.py) checks this identity in $\mathbb F_2(x)$ by clearing denominators. All trace denominators are nonzero in every component by the index bounds. By invariance under squaring, (1) becomes
$$
                        \operatorname{Tr}(A^5+A^9+A^{11})=0.
$$

Use [the logarithmic derivative formula](paired.md#3-a-binary-digit-of-the-conductor) for the traces of $A^j$. The coefficients through degree 11 depend only on $p\bmod48$, since $t^{48}+1=(t^3+1)^{16}$ vanishes through degree 15 and $(p-1)/2$ retains its parity. Negating the index leaves the series unchanged. The calculation below follows by the polynomial recurrence in the audit.

| Representative up to sign modulo 48 | 1 | 5 | 7 | 11 | 13 | 17 | 19 | 23 |
|---|---|---|---|---|---|---|---|---|
| Sum of coefficients 5, 9 and 11 | 0 | 0 | 0 | 1 | 1 | 1 | 1 | 0 |

This contradicts (1) precisely in the four stated pairs of classes. The proof does not require a global half of an elliptic curve point. It still assumes a common square class and therefore does not remove the separate arithmetic input in the Lucas application.

Run `python3 audit_cycle.py` alongside the one-unit and paired audits. There is no Lean verification of the new argument. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.

## 5. The coefficient constraint removes five more residues

For Lucas parameters we can use the scalar discarded in passing to ratios. Let $P,Q$ be coprime odd integers with nonzero discriminant $\Delta=P^2-4Q$, nonzero roots and nontorsion ratio. Take $s=1,-1$ for the target $p,2p$ respectively and $z=s(P^2/Q-2)$. Assume $z\equiv5\bmod8$ and that all $B_i$ have one square class. Then

| Case | Necessary conditions |
|---|---|
| $s=1$, $Q\equiv7\bmod8$ | $p\mid\Delta$ and $p\equiv1,5\bmod24$ |
| $s=-1$, $Q\equiv5\bmod8$ | $p\equiv1\bmod6$ |

These implications require no unit rank hypothesis once the square ratios are known.

**Proof.** Let $D_i=sQ(z-\eta_i)$, $\pi_i=2-\eta_i$. All $B_i$ are positive in the given real embedding. Indeed their signs agree, and the alternatives $z>\max\eta_i$ or $z<\min\eta_i$ give both signs since the traces straddle one. Inside their range the two extreme traces give positive ratios. Thus $|z|<2$ and $Q>0$.

At any prime away from $p$, at most one $D_i$ can be divisible there. Indeed a divisor cannot divide $Q$, and differences of distinct traces have no such divisors. Since $1-\eta_i$ are units and the ratios square, all these valuations are even. Write $e\in\{0,1\}$ for the common parity over $p$. The element
$$
                  U_i=\frac{-D_i}{(1-\eta_i)(-\pi_i)^e}
$$
has even valuations everywhere and is congruent to a square modulo four at two. Indeed $-sQ\equiv1\bmod4$, $B_i\equiv1\bmod4$, and $-\pi_i\equiv 2+\eta_i=\eta_{i/2}^2\bmod4$.

The square class of $U_i$ is invariant under the Galois group by the square ratios of $B_i$ and the sine square ratios of the $\pi_i$. Therefore $K(\sqrt{U_i})/\mathbb Q$ is Galois and abelian, since the kernel over the cyclic quotient is central of order at most two. The extension over $K$ is unramified at every finite place. At two use the separable reduction of the quadratic polynomial obtained by subtracting a unit square modulo four. Thus ramification over $\mathbb Q$ is confined to $p$, with inertia order exactly $[K:\mathbb Q]$. The fixed field of inertia is unramified at every finite prime, since the group is abelian. Minkowski’s discriminant bound makes this fixed field $\mathbb Q$. Hence $U_i$ is square.

Taking signs gives $(-1)^e=-s$. At $s=1$ we have $e=1$, so $p\mid\Delta$ from $D_i=\Delta+Q\pi_i$. Reducing the square $D_i/((1-\eta_i)\pi_i)$ at $\pi_i$ gives $-Q$, since $p$ has valuation $(p-1)/2>1$. Now $Q\equiv P^2/4\bmod p$ is a nonzero square. Thus $p\equiv1\bmod4$.

For a dyadic unit square $1+4w$, the global residue trace of $w$ vanishes, by writing a square root as $1+2t$. At $s=-1$ apply this to $U_1=Q B_1$. The necessary condition is $\operatorname{Tr}(1+A)=0$. At $s=1$ apply it to
$$
 U_1\eta_{1/2}^2=(-Q) B_1(1-4/\pi_1),
$$
giving $\operatorname{Tr}(A+1/x)=0$. By [the two masks](gram.md#2-two-descriptions-of-the-matrix), or directly by the negative signs of $1+\eta_1$ and $\eta_{1/2}$ paired against $-1$,
$$
 \operatorname{Tr}A=d-\lfloor p/3\rfloor,\qquad
 \operatorname{Tr}(1/x)=\lceil d/2\rceil\pmod2,\qquad d=(p-1)/2 .
$$
Substitution gives the table.

**Combined scope.** Under the hypotheses of [the earlier all-coefficient corollary](plus.md#4-putting-the-centers-together), $p\ge29$, inertness of two and full circular digit rank, the conclusion for every $2^a p^b$ now holds unless
$$
                  p\equiv7,43,53,55,91,101\pmod{144}.
$$
Indeed a missing witness in this shallow case gives the square ratios by the earlier norm and digit argument. Intersecting the fourteen residual classes above with the necessary conditions in the table leaves $1,7,43,53,55,91,97,101,121$ modulo 144. The three classes $1,97,121$ are $1\bmod8$, impossible under inertness since both $-1$ and two are squares modulo $p$. The other coefficient cases and the sampling argument are unchanged. We do not know whether any of the remaining six classes contains a counterexample.

## 6. A single ratio can suffice

The following reduction works at all centers when $Q\not\equiv2\bmod4$. It does not assume a class-number bound. It explains when it suffices to test the doubling orbit, even when two splits.

**Lemma.** Let $K=\mathbb Q(\zeta_p)^+$, $G=\operatorname{Gal}(K/\mathbb Q)$ and $J\subseteq G$ have power-of-two index. Suppose $U\in K^\times$ has even valuations at every finite place and is square modulo four after removing local square factors at two. If its square class is fixed by $J$, then $U$ is square.

To prove this let $k=K^J$. The field $k$ has no quadratic extension unramified at every finite place, even allowing ramification at infinity. Indeed if it had one, the finite binary space generated by the conjugate square classes defining such extensions would have a nonzero element fixed under $\operatorname{Gal}(k/\mathbb Q)$, because its nonzero elements are odd in number and all orbits have size a power of two. A compositum of unramified extensions is unramified at finite places. The fixed class therefore gives a central quadratic extension over the cyclic quotient, impossible by exactly the inertia argument of §5 with $k$ replacing $K$.

Now $K(\sqrt U)/k$ is abelian by the same cyclic quotient argument, and unramified at all finite places away from $p$. Its inertia above $p$ has order $[K:k]$, since $K/k$ is totally ramified there and the extension over $K$ is unramified. A nonsquare $U$ would therefore yield a quadratic extension of $k$ unramified at every finite place on taking the fixed field of inertia. This proves the lemma.

**Application.** Assume a missing Lucas witness at $p$ or $2p$. With $D_i=sQ(z-\eta_i)$ as before, take $\lambda_i=1$ when $P$ is even or $4\mid Q$, and $\lambda_i=1+c\eta_i$ for odd coefficients, $c=\pm1$ with $c\equiv sQ\bmod4$. Let $V_i=D_i/\lambda_i$. For any multiplier $r$ whose class in $G$ generates a subgroup of power-of-two index, the single condition
$$
                              V_r/V_1\in K^{\times2}
$$
implies that **every** $V_i/V_1$ is square. Indeed the [norm and digit calculation](half.md#the-field-and-the-initial-test) gives even valuations of $V_1$ away from $p$ and a constant binary digit. Remove $\pi_1^e$ as before and adjust by a sign to set the digit to zero. The adjusted class is still fixed by $r$ since $\pi_r/\pi_1$ is square. The lemma now applies. In particular $r=2$ works whenever the number of primes above two is a power of two. If $d$ itself is a power of two even the trivial subgroup suffices. In general this leaves the single ratio to be proved and does not make the field hypotheses automatic.

For an additional arithmetic refinement when $s=-1$ and $Q\equiv5\bmod8$, see [the triangle using the known square at index zero](triangle.md).


For the rational plus-one obstruction itself, no Lucas failure is needed to make the same reduction when the subgroup is nontrivial. Write $z=a/b$ in lowest terms and let $V_i=b B_i$. The integers $a,b$ are odd and $V_i\equiv b\bmod4$. At a prime outside $p$ at most one numerator $a-b\eta_i$ can vanish on reduction, since $a,b$ are coprime and trace differences are units there. Hence the single square ratio $V_r/V_1$ with $r\not\equiv\pm1\bmod p$ forces the valuations of $V_1$ even off $p$. The adjustment and lemma just proved supply all ratios. This reasoning applies unchanged at minus one with $V_i=(a-b\eta_i)/(-1-\eta_i)$, and at shallow infinity with $V_i=a-b\eta_i$ and $4\parallel b$.
