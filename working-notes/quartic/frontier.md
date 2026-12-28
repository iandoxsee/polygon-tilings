# A small obstruction at 21 and 42

The [full proposed proof](paired.pdf) uses this calculation in §3. [CubicNorm.lean](../lean/FirstPrimes/CubicNorm.lean) verifies the finite norm obstruction.

[Back to the proposed classifications](README.md) · **Exploratory lemma.** This calculation eliminates one square class at each index. It does not classify either index.

The indices with $\varphi(n)=12$ are 13, 21, 26, 28, 36 and 42. The [addendum](eleven.pdf) treats the first and third. The [doubling argument](../nine/doubled.pdf) treats the fourth and fifth. At 21 and 42 the real field has degree six again. The possible square classes are different. Here is one of them that can be discarded by hand.

Take $u=2\cos(2\pi/21)$ and $K=\mathbb Q(u)$. Put
$$
v=-2u^5-2u^4+10u^3+8u^2-12u-3,\qquad T=(7+v)/2.
$$
The relation $g(u)=0$ for
$$
g(Y)=Y^6-Y^5-6Y^4+6Y^3+8Y^2-8Y+1
$$
gives $v^2=21$. Hence $T$ is totally positive with norm $7^3$. This is a natural class to test when 7 divides the cyclotomic factor to odd multiplicity. It is important to keep the displayed choice of $v$ tied to the displayed generator $u$.

**Claim.** For every $x\in\mathbb Q$ and either sign $\delta=1,-1$,
$$
T\left(x+\frac1{2+\delta u}\right)
$$
is not a square in $K$. The two signs correspond to 21 and 42 respectively.

**Proof.** Modulo 5 the polynomial $g$ factors into two distinct irreducible cubics
$$
g_1=Y^3+4Y+2,\qquad g_2=Y^3+4Y^2+3.
$$
Check by multiplying and testing possible roots. Thus the two reductions lie in fields of 125 elements. The values of $v$ in order are $1,-1$, and those of $T$ are $4,3$. For a square unit its residue has square norm to $\mathbb F_5$.

For integral $x$ at 5, find the norms in the two fields. The entries below are the two norms in order. The last column gives the norms of $T$ itself.

| Sign | 0 | 1 | 2 | 3 | 4 | Pole |
|---|---|---|---|---|---|---|
| $+$ | 1, **3** | **2**, 4 | 4, **3** | 1, **2** | **2**, **3** | 4, **2** |
| $-$ | **3**, 1 | **3**, 1 | **3**, 4 | **2**, **2** | 4, **2** | 4, **2** |

To reproduce a column without arithmetic in a number field, set $B_i(s,t)=s^3+a_i s^2t+b_i st^2+c_i t^3$ where $g_i(Y)=Y^3+a_iY^2+b_iY+c_i$. The norm of $s+t u$ is $B_i(s,-t)$. Thus for each $i$ evaluate
$$
 T_i^3\,B_i(2x+1,-\delta x)/B_i(2,-\delta)
 \pmod 5 .
$$
No entry vanishes. Every column contains 2 or 3, a nonsquare. At a pole of $x$, odd valuation rules out a square immediately. For even valuation clear the pole by a square power of 5. The leading unit of $x$ multiplies both norms by the same nonzero cube. Their square characters remain opposite. This proves the claim.

**Limit.** The test addresses the specified $T$ relative to one chosen root. Replacing $v$ by its negative while keeping $u$ fixed is a different test. An argument for all possible classes must track this distinction under conjugation. The obstruction gives no conclusion for the remaining classes.

This calculation grew out of the project using Astra 6.3 extensively. ChatGPT and Codex assisted with this extension and its checks.
