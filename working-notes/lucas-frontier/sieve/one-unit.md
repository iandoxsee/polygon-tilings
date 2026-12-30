# One unit rules out the final half

**Paper proof draft.** The [four-conjugate argument](half.md) used a new binary obstruction calculation at each prime. At the center at infinity, a single explicit unit and the same four conjugates work at every prime. The unit is negative only where the curve forces one particular coordinate of a half to be positive. Quadratic reciprocity then forces zero parity. A trace calculation in characteristic two gives one.

Take a prime $p\ge17$, $d=(p-1)/2$, $K=\mathbb Q(\zeta_p+\zeta_p^{-1})$. Write $\eta_j=\zeta_p^j+\zeta_p^{-j}$. Let $\sigma$ act by doubling indices, $B=\mathcal O_K/2$, and
$$
 L(v)=(\sigma v-v^2)/(2v^2)\bmod2
$$
on dyadic units, stripping off even powers of two when necessary, as in [the earlier draft](half.md#the-field-and-the-initial-test). Use $\operatorname{Tr}$ for the sum of the binary traces in $B$.

**Theorem.** Suppose two is inert in $K$ and the $d$ circular units of the earlier draft have independent $L$ values. For coprime nonzero integers $P,Q$ with distinct roots of $X^2-PX+Q$ of nontorsion ratio, let $U_0=0,\ U_1=1,\ U_{j+2}=PU_{j+1}-QU_j$. Whenever
$$
 n=2^a p^b,\qquad a\ge0,\quad b\ge1,\qquad
 (n/(\gcd(n,2)p))\,v_2(Q)\ge3,
$$
some prime outside $P^2-4Q$ first divides $U$ at $n$ and has odd valuation there. For example this includes every such index when $8\mid Q$, and all $b\ge2$ for any even $Q$.

The hypotheses on $p$ hold automatically if $d$ is prime and 2 is a primitive root modulo $d$. Examples include $23,59,107$. No assertion of infinitude is needed. A broader sufficient condition using odd class number is given below.

![Three intervals where the test unit is negative and the smallest root is forced.](one-unit.svg)

The **final obstruction** in §§1–3 itself needs neither inertness nor a class-number hypothesis. They enter when producing a global half with the prescribed local data. This does not settle the shallow disc, the other centers or split-prime synchronization.

## 1. Select one coordinate at the real embeddings

Use the untwisted quartet
$$
 (a,b,k,f)=(\eta_1,\eta_5,\eta_7,\eta_{11}),\qquad
 r=(a-b)(f-k),\quad t=(a-k)(f-b).
$$
The four traces are distinct for the indicated primes. On the cubic $Y^2=X(X-r)(X-t)$ use the third Kummer coordinate $V=X-t$ of a global half, with the root convention of [the curve argument](half.md#the-curve-and-its-centers). This coordinate has even valuations at every finite prime. Indeed $r,t,r-t$ are units away from $p$ with valuation two at the unique prime over $p$, where a square rescaling gives distinct roots modulo that prime.

Choose the ordinary unit $W=-\eta_2\eta_6$. The traces are units by the cyclotomic norm of $1+\zeta_p^j$. At the embedding indexed by $0<x=j/p<1/2$, the condition $W<0$ means
$$
 \cos(4\pi x)\cos(12\pi x)>0,\qquad\text{equivalently}\qquad
 \cos(8\pi x)>1/2.
$$
This gives the three intervals $(0,1/24),(5/24,7/24),(11/24,1/2)$. On them $t<0$ and $r-t>0$. In fact
$$
 t=-16\sin^2(6\pi x)\sin(8\pi x)\sin(16\pi x),\qquad
 r-t=16\sin^2(12\pi x)\sin(2\pi x)\sin(10\pi x).
$$
None of the sine factors vanishes there at the embeddings. Hence $t$ is the smallest root and $V$ has positive sign there.

## 2. The forced zero

By Hilbert reciprocity for $(W,V)$ the product of the dyadic symbols is one. Indeed all odd valuations are even and no real place contributes. Thus
$$
                  \operatorname{Tr}(L(W)L(V))=0. \tag{1}
$$
For the local formula, divide the units at an unramified dyadic place by squares to write them as $1+2a,1+2b$. Their digits are $\bar a^2,\bar b^2$. The Hilbert bit is the residue trace of $\bar a\bar b$. Here are details. If $\bar a=0$, the first element gives a split or unramified extension and the bit is zero. Otherwise a unit norm $x^2-(1+2a)y^2$ has integral $x,y$. Indeed the expression $(x-y)^2+2y(x-y)-2ay^2$ has negative valuation when $y$ has negative valuation, separating the cases $v(x-y)\le v(y)$ and $v(x-y)>v(y)$. A unit with residue one gives $x-y\equiv1\bmod2$, so the possible $\bar b$ satisfy $\bar b=\bar y+\bar a\bar y^2$. This is precisely the trace-zero condition on $\bar a\bar b$ by the Artin–Schreier criterion. Conversely taking $x-y=1$ realizes the desired residue modulo four, and a ratio one modulo four pairs trivially against units. This proves the formula since the trace is unchanged by squaring.

## 3. A universal trace contradiction

Suppose a nonzero global point $T$ is formal at every dyadic place with $(-X(T)/Y(T))/2\equiv1\bmod2$. Suppose $T=2H$ globally and take $V=X(H)-t$. By the [one-digit calculation](half.md#the-one-digit-calculation), adding the first two digits gives
$$
 L(V)=R+i^2D_s+j^2(1+D_s+D_t),\qquad i^2+i=R,\qquad j^2+j=Z,
$$
where $R=r\bmod2$, $Z=t\bmod2$, $D_s=L(r-t)$ and $D_t=L(t)$. We will eliminate the unknown choices $i,j$ even when there are several dyadic places.

Write $u=\eta_1\bmod2$ and $\lambda=L(W)$. Using $\eta_{j+1}=u\eta_j+\eta_{j-1}$ modulo two, $L(\eta_i-\eta_j)=\eta_j/(\eta_i+\eta_j)$ and $L(\eta_i)=1/\eta_i^2$ gives
$$
 R=u^{16}+u^{10}+u^8+u^6,\quad Z=u^{18}+u^{14},\quad
 D_s=\frac{u^2}{u^4+u^2+1},\quad D_t=1+u^{-8},\quad
 \lambda=\frac{u^8+u^4+1}{u^8+1}.
$$
The potential zeros $u=0,1$ or $u^2+u+1=0$ would force a reduced primitive $p$-th root to have order $1,3$ or $5$, respectively. The key identities are
$$
 \lambda D_s=g+g^2,\qquad \lambda(1+D_s+D_t)=h+h^2,\qquad
 g=\frac{u^2}{u^4+1},\quad h=\frac{u^4+u^2+1}{u^6+u^4}.
$$
These follow by clearing denominators. Hence $\operatorname{Tr}(i^2\lambda D_s)=\operatorname{Tr}((i^2+i)g)$ and likewise for $j$. Consequently
$$
 \operatorname{Tr}(\lambda L(V))=\operatorname{Tr}((\lambda+g)R+hZ)
 =\operatorname{Tr}\left(u^{14}+u^{12}+u^{10}+u^2+\frac{u^2}{1+u^4}\right)=1.
$$
Indeed the fraction is $y+y^2$ with $y=(1+u)^{-2}$. For $0<k<p$, $\operatorname{Tr}(u^k)=1$ exactly when $k$ is a power of two. Expand by the binary digits of $k$. The exponents of $\zeta_p$ are signed sums of distinct powers of two, nonzero because the largest dominates and bounded in absolute value by $k$. Pairing opposite exponents gives $2^{\operatorname{popcount}(k)-1}$ terms $\eta_j$, each of trace one by the geometric sum. This proves the contradiction with (1).

## 4. Producing the half

First work at $p$ or $2p$, with $8\mid Q$. At a failure, the [norm and unit argument](half.md#the-field-and-the-initial-test) gives even ideal valuations for
$$
 D_i=P^2-2Q-sQ\eta_i,\qquad s=1\ \text{at }p,\quad s=-1\ \text{at }2p
$$
except possibly for a common parity $e$ at the prime over $p$. The rank assumption implies odd ordinary class number and that an element with even valuations and zero digit is square. Since $D_i\equiv1\bmod4$ and $L(-(2-\eta_i))=0$, the elements $D_i(-(2-\eta_i))^e$ are squares. Ratios of $2-\eta_i$ are squares by the sine quotient identity. Multiplying over the quartet therefore gives a point on $Z_0^2=\prod_{v=a,b,k,f}(z-v)$ with $z=s(P^2/Q-2)$.

For clarity, follow [the deep descent](half.md#synchronizing-the-local-choices) in this special case. Set $h_0=1/z$ and $m=v_2(h_0)\ge3$. Map to the cubic by
$$
 M=(f-b)(f-k),\qquad X=M(z-a)/(z-f),\qquad Y=M(f-a)Z_0/(z-f)^2.
$$
Write $A$ for the resulting point and $C=(M,M(f-a))$ for the center at infinity. We have $(Y(A)/Y(C))^2\equiv1\bmod8$ so at the unique dyadic place choose the sign to give $Y(A)/Y(C)\equiv1\bmod4$. The slope for $A-C$ is $(Y(A)+Y(C))/(X(A)-M)$ and $X(A)-M=Y(C)h_0/(1-fh_0)$. Hence $T=A-C$ is formal of depth $m-1$ with leading digit one in $w=-X/Y$, whose leading term is the reciprocal slope.

Every nonzero formal global point has a global half. Indeed $w^2(X-e_i)\equiv1\bmod4$ for $e_i=0,r,t$, so all three coordinates are square by the rank assumption and even valuations. At depth $l\ge2$ choose signs of their square roots $u_i$ so $u_1/u_0,u_2/u_0\equiv1\bmod4$ and $\prod u_i=-Y$. This is possible since the squared ratios are one modulo eight at a single place. The half with abscissa $(u_0+u_1)(u_0+u_2)$ then has depth $l-1$ with the same leading digit by $[2]w=2w+O(w^3)$. Repeat to depth one, contradicting §3.

Finally [sample](universal.md#why-one-position-gives-an-infinite-family) with stride $n/(\gcd(n,2)p)$, so the sampled second coefficient is $Q$ raised to that power. Every prime of the stride divides the sampled target $p$ or $2p$, so first occurrence there gives first occurrence at $n$ and odd valuation is preserved.

## 5. When the unit condition follows symbolically

Choose an odd lift $g$ of a primitive root modulo $p$. The $d$ conjugates of
$$ E_g=\zeta_p^{(1-g)/2}(1-\zeta_p^g)/(1-\zeta_p) $$
generate the real circular units. Multiplying successive conjugates gives $E_{g^j}$, including $E_{g^d}=-1$, and the odd representatives modulo $2p$ occur up to sign. Thus their digit rank tests exactly the same condition.

Use the group ring $\mathcal R=\mathbb F_2[X]/(X^d-1)$, where $X$ acts by the automorphism indexed by $g$. The conjugates of $\eta_1$ give an orthonormal basis of $B$ for the trace pairing by $\eta_i\eta_j=\eta_{i+j}+\eta_{i-j}$ and the trace formula. The embedding coordinate vectors give a permuted orthonormal basis for sign vectors as well. Thus on the conjugate generators, $L,N$ respectively act by multiplication by polynomials $\ell,\nu\in\mathcal R$. Applying the reciprocity calculation of §2 to all pairs of circular units gives equality of their digit and sign Gram matrices, or
$$
 \ell(X)\ell(X^{-1})=\nu(X)\nu(X^{-1})\quad\text{in }\mathcal R .
$$

* Suppose the ordinary class number is odd and $2^j\equiv-1$ modulo the odd part of $d$ for some $j\ge0$. Every irreducible factor of $X^d-1$ is self-reciprocal since inversion on its roots is Frobenius to the $j$th power. If a factor $F$ divides $\ell$, it therefore divides $\nu$. Then $(X^d-1)/F$ annihilates both, contradicting [injectivity of the pair at odd class number](half.md#why-changing-the-quartet-cannot-fix-the-five-stops). Thus the digit rank is full. Inertness is still required in §4.
* If $d$ is prime and two is primitive modulo $d$, then $X^d-1$ has just the factors $X-1$ and the irreducible all-ones polynomial. The sign polynomial has odd weight by $\operatorname{Norm}E_g=-1$, and is nonconstant as a sign vector. Indeed up to overall sign take $1<r<p$ odd representing $\pm g$, then $\sin(rj\pi/p)/\sin(j\pi/p)$ takes opposite signs at $j=1$ and $\lceil p/r\rceil\le d$. Hence $\nu$ is invertible, and so is $\ell$. Inertness is automatic because the class of two modulo signs is nonidentity in a group of prime order.

Run `python3 audit_one_unit.py` to check the rational identities over $\mathbb F_2(u)$ and the real signs. These calculations do not verify the global descent. No Lean verification of the new argument is claimed. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.

## 6. Extension at the two even centers

With inertness and full digit rank as in §4, the prime and twice-prime conclusions also apply for even $P$ if $p\bmod385$ is one of the 120 classes printed by [the residue check](check_period.py). This extension uses a finite calculation on residues. The even input coefficient stays even on sampling (the companion trace at every positive stride is zero modulo two). Hence this includes the same $2^a p^b$ families, with no valuation restriction on $Q$.

Indeed $D_i\equiv-Q(2+s\eta_i)\bmod4$ has constant digit. Thus for the proper common sign $\delta$ we have $L(\delta D_i(2-\eta_i)^e)=0$, and the quartic still has trivial twist. Use the deep descent in [the earlier proof](half.md#synchronizing-the-local-choices) at the center $2$ or $-2$ agreeing with $z$ modulo eight. The pair $(R,Z)$ in the one-digit calculation is now divided by $\eta_1\eta_5\eta_7\eta_{11}$ since the four inputs become reciprocal traces modulo two. The entire final trace in §3 is therefore replaced by
$$
 \operatorname{Tr}(A(u)/B(u)),\qquad
 A=\mathtt{5144},\quad B=\mathtt{1501151},
$$
with hexadecimal bit $i$ denoting the coefficient of $u^i$.

Let $\psi=1+\sum_{i=1}^{(p-1)/2}\eta_i$ as a polynomial in $u$. Its roots are the distinct reduced traces. For $C=A\psi'/\psi\bmod B$ of degree less than $\deg B$, the desired trace equals the coefficient of $u^{\deg B-1}$ in $C$. Indeed the proper fraction $A\psi'/(B\psi)$ has zero coefficient of $1/u$ at infinity. Its decomposition into $C/B$ and a sum of simple fractions at roots of $\psi$ gives the identity by comparing this coefficient. The denominators are coprime by the direct recurrence check below.

The recurrence for $(\eta_i,\eta_{i+1})$ modulo $B$ returns to $(0,u)$ after 4620 steps and the sum over that period is zero. Thus $\psi\bmod B$ depends only on $p\bmod9240$. So does $\psi'$ because $B$ is a square. The script checks the period and computes the coefficient for all 1920 invertible classes modulo 9240, checking coprimality and that the result descends to the stated classes modulo 385.
