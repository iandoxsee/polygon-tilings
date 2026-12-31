# Independent sign changes at squarefree levels

**Proof draft for review.** Ian Doxsee used Astra 6.3 extensively. We assume [Mixed digits, §§1–4](mixed-digit.md), including its analytic inputs. This extension is a written argument.

Let $K=pR$ be odd and squarefree, $p$ prime and $R>1$. Let $s=-1$ modulo $p$ and $s=1$ modulo $R$. We use $j,J$ of [Mixed digits, §2](mixed-digit.md).

**Claim.** $j(st,1)=j(t,1)$ cannot hold for every residue $t$ modulo $K$, including nonunits.

### A pair of inverse comparisons

A period on the affine chart is a period everywhere on the product of projective lines. The factor move in §2 there replaces each infinity by zero, multiplying the remaining coordinates by the corresponding prime. This applies to $j$ itself and commutes with $s$. Write $F(x,y)$ for $j$ in projective coordinates, with $x$ the component at $p$ and $y$ the remaining components. Thus our hypothesis gives
$$
                    F(-x,y)=F(x,y).
$$
The same symmetry holds for $J(x,y)=F(x,y)+F(2x,2y)$ in these coordinates. The critical point is that we can negate the first coordinate **without** negating the rest.

Write $\tau z=z/(1+z)$ on the remaining projective lines. The four-term relation gives
$$
 J(x,1+z)=F(x-1,z)+F(1-1/x,\tau z)
$$
for finite $x\ne0$, with no restriction on $z$. The transformations of $z$ are projective maps even when individual denominators vanish. Comparing $x$ and $-x$ and using the assumed symmetry gives
$$
 V_x(z)=V_{1/x}(\tau z),\qquad V_x(z)=F(x-1,z)+F(x+1,z).
$$
Apply this at $1/x$ as well. Thus $V_x$ is invariant under $\tau^2$ and hence under $\tau$, since $\tau$ has odd order $R$. This holds at $x=0$ too, where $V_0=0$ by hypothesis. Since steps of two generate the additive group modulo $p$, every difference $F(a,z)+F(b,z)$ for finite $a,b$ is invariant under $\tau$.

For nonzero finite $a,b$, the symmetry $j(e,c)=j(2c,e)$ gives
$$
                 F(a,z)=F(2/a,2/z).
$$
Thus the same difference is invariant under the conjugate shear as well. Together the two shears act transitively on the product of the remaining projective lines. Indeed the conjugate is an upper shear with a unit parameter, and powers isolate each component by CRT. Therefore the difference is constant in $z$.

### The two exceptional coordinates

Consequently $J(a,z)=A(a)+U(z)$ for finite $a\ne0$. Choose $U(z)=J(1,z)$. Set $T(z)=J(0,z)+U(z)$. This is invariant under $\tau$ by the result for all finite $F$ differences, since multiplication by two normalizes the lower shears. The sum rule of [Mixed digits, §2](mixed-digit.md) gives
$$
       J(\infty,z)=\sum_{a\bmod p}J(a,z)=J(0,z)+\text{constant},
$$
as $p-1$ is even. Also $J(a,z)=J(1/a,1/z)$ by symmetry in the original pair. Taking $a=1$ shows $U(z)=U(1/z)$. Taking $a=0$ shows $T(z)+T(1/z)$ is constant. Thus $T$ is invariant also under the upper shear, and is constant. On the affine chart $J$ is now a sum of two functions, one missing the first coordinate and the other missing all remaining coordinates. This contradicts [Mixed digits, equation (1)](mixed-digit.md).

### A sufficient test using only multiplicative orders

Let $T_K(x,u)$ denote the upper-quarter change from [Common quarter](common-quarter.md). For a finite list $L$ of units modulo $K$ write $\delta_t f(x)=f(tx)+f(x)$. Define
$$
 b=v_2(p-1),\qquad
 e_t=\max\big(0,v_2(\operatorname{ord}_p t)-v_2(\operatorname{ord}_R t)\big).
$$
Then
$$
 2^{-b}+\sum_{t\in L}2^{-e_t}\le\tfrac12
 \quad\Longrightarrow\quad
 \prod_{t\in L}\delta_t T_K(x,u)\ne0\quad\text{for some }x,u.       \tag{1}
$$
Indeed the comparison before (B) in [All odd, §2](../even/all-odd.md) gives $T_K(2x,u)=j(ux,1)+j(x,1)$, including zero. Choose $u$ an odd positive lift of a generator of the subgroup of order $2^b$ at $p$ with identity at $R$. Write $N=\delta_u$. The hypothesis forces $e_t>0$. Raising $t$ to its order at $R$ isolates the $p$ coordinate with order having two-part $2^{e_t}$. Raising again to an odd power leaves the unique subgroup of that order at $p$. Thus $u^{2^{b-e_t}}$ is a power of $t$, so $\delta_t$ divides $N^{2^{b-e_t}}$ by the geometric sum and the characteristic-two power rule. If the test vanished identically, then $N\prod_{t\in L}\delta_t$ would kill the affine function $j(x,1)$. All differences commute, so it follows that
$$
             N^{1+\sum_t2^{b-e_t}}j=0.
$$
The exponent is at most $2^{b-1}$ by (1). But $N^{2^{b-1}}=\delta_s$, contradicting the claim.

For [Common quarter](common-quarter.md) take $L$ to consist of 2 and every missing coefficient prime, subject to that argument's hypotheses. For an odd part $m$ with radical $K$ the same proof applies by projecting to $K$ with $x=(m/K)y$ as in [All odd, §1](../even/all-odd.md). Unit multipliers lift, the prime divisors are unchanged, and the interval reduces by reflection. For the odd-index [missing-prime argument, §§1–3](../missing.md) take only the one missing prime in its coefficient domain. There it suffices that $e_\ell\ge2$. The same omission of 2 works for the [joint test](../interval/joint.md) under its own hypotheses.

These are sufficient conditions. A failed inequality does not imply a vanished test. No claim is made for a prime level or for an arbitrary local odd-order period. Our comparison uses independent negation in $F$ itself. With only an arbitrary local period of $J$, global negation also reflects $z$, turning $\tau$ into its inverse and defeating the two-step argument.

For example take $(P,Q)=(4,3)$ and $K=7\cdot17$. At $p=17$, $b=4$. The orders of 2 and 3 at 17 are 8 and 16, and at 7 they are 3 and 6. Thus $e_2=e_3=3$ and the cost is $1/16+1/8+1/8=5/16$. This gives every $2^a7^c17^d$ with $a\ge0$, $c,d\ge1$ via the common test.

Run [audit_reflection.py](audit_reflection.py) with Python 3. It checks the reflection obstruction directly via the original floors for 181 choices of $(K,p)$ through $K=405$. It also tests (1) on 3,010 qualifying lists of one to three small multipliers, 289 including 2 and at least one other multiplier with all entries distinct. These finite checks passed.
