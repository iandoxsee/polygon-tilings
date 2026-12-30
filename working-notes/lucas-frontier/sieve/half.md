# Four conjugates and descent at two

**Computer-assisted theorem draft.** Fix coprime nonzero integers $P,Q$ for which the roots of $X^2-PX+Q$ are distinct with nontorsion ratio. A witness is a prime outside $P^2-4Q$ first dividing $U_n$ at $n$ to odd order, where $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$.

**Result.** For every prime $17\le p\le499$ except $163,277,349,397,491$, every $2^a p^b$ with $a\ge0,b\ge1$ has a witness, for both signs of the discriminant. The same calculation works at 11, and at 13 with the single exception $n=13$, $(P,Q)=(\pm1,2)$. In the five omitted cases the method stops. They are not counterexamples.

![Prime families covered and five open cases](prime-position.svg)

**General criterion.** For any prime $p\ge11$, successful completion of the unit, initial sign, injectivity and local tests below for every possible input row implies witnesses at $p$ and $2p$, allowing any explicitly listed admissible center exceptions. The quartet can vary with the row. All tests after specifying the twists use binary linear algebra. No elliptic rank calculation or search for generators is required. At 13 and 23 use the special twice-odd twists in the rational parameter section instead of requiring the initial twice-odd test to exclude every match.

![From depth nine to depth one by choosing successive global halves](half.svg)

The idea is that every candidate lies close at two to one of a few known points. How close is unknown and can be arbitrarily large. Halving repeatedly brings this unknown distance down to one binary digit. At that digit the three real signs of a half-point can contradict its existence. When two splits we have to rule out choosing different signs or different halves at different places.

## The field and the initial test

Let $p\ge11$ be prime, $\zeta=e^{2\pi i/p}$, $\eta_i=\zeta^i+\zeta^{-i}$, $K=\mathbb Q(\eta_1)$ and $d=(p-1)/2$. Use $s=1$ at $p$ and $s=-1$ at $2p$. Set
$$ z=s(P^2/Q-2),\qquad D_i=P^2-2Q-sQ\eta_i,\qquad \pi_i=2-\eta_i. $$
At a failure $D_i$ has even ideal valuations except possibly above $p$, as in [the norm argument](more-covers.md#1-determining-the-twist-with-two-linear-maps). Indeed at any other divisor the trace is fixed in the prime field, giving a unique degree-one place, and the reduced root ratio has the required order. Two cannot occur since the ratio in characteristic two has order at most three. The unique place over $p$ has generator $\pi_1$.

Write $B=\mathcal O_K/2$ and $\sigma(\zeta)=\zeta^2$. For a local unit define
$$ L(v)=(\sigma v-v^2)/(2v^2)\bmod 2\in B. $$
Two is unramified, so this makes sense in the product of completions. Multiplication becomes addition and squares vanish. Extend to even dyadic valuations by stripping off even powers of two componentwise. Record also the vector of negative real signs $N(v)$.

Use the $d$ circular units $-1$ and $E_j=1+\sum_{i=1}^{(j-1)/2}\eta_i$ for odd $3\le j<p$. **Require** the pairs $(L,N)$ to have binary rank $d$. Thus these units span all unit square classes by Dirichlet, and the ordinary class number is odd by the circular unit index formula for prime conductor (Washington, *Introduction to Cyclotomic Fields*, Chapter 8). Consequently any element of everywhere even valuations is a unit times a square. Its pair belongs to the span and determines its square class.

For $Q\equiv2\bmod4$, $L(D_1)=\eta_1^2$ in $B$. Also $L(\pi_1)=1$ and $N(\pi_1)=0$ since $2+\eta_1$ is a square. Test the two possible parities $e$ at $p$ by requiring $(L(D_1)+e,N(D_1))$ to be in the span. The negative signs of $D_1$ are a prefix or suffix in order of decreasing $\eta_i$. Require that none passes.

Otherwise take $c=0$ for even $P$ or $4\mid Q$, and $c=\pm1$ congruent to $sQ\bmod4$ for odd coefficients. Then $L(D_1)=L(1+c\eta_1)$ up to adding a constant bit. Indeed $D_1$ is respectively congruent modulo four to $-Q(2+s\eta_1)$, $1$ or $-(1+c\eta_1)$. Test both constant bits against all prefix and suffix signs as above. Require every match to give $N(1+c\eta_1)$ up to complementation, with the same constant added to $L$ and $N$. This gives
$$ D_i=\delta(1+c\eta_i)\pi_i^e W_i^2,\qquad W_i\in K,\qquad \delta=\pm1 $$
by conjugating the square class. The sign is common. The $\pi_i/\pi_1$ are squares by the sine quotient identity.

## The curve and its centers

Choose four distinct traces $a,b,k,f$. Put $u=\prod_v(1+cv)$ over these four traces. Multiplication gives
$$ Z^2=u\prod_v(z-v). $$
Use the elliptic curve $Y^2=X(X-r)(X-t)$ with
$$ M=u(f-b)(f-k),\quad r=u(a-b)(f-k),\quad t=u(a-k)(f-b), $$
$$ X=M(z-a)/(z-f),\qquad Y=M(f-a)Z/(z-f)^2. $$
Call the point $A$. Each difference of traces is a unit away from $p$ and of valuation one at $\pi_1$ by factoring the difference in $\mathbb Q(\zeta)$ into two root differences. Thus $r,t,r-t$ have valuation two there and zero elsewhere. Here $1\pm v$ are units by the cyclotomic norm formula.

For every global point the three Kummer coordinates $X-e_i$, $e_i=0,r,t$, have even valuations everywhere. At $\pi_1$ divide $X,r,t$ by $\pi_1^2$ and $Y$ by $\pi_1^3$. Now at each place the roots are distinct on reduction. A denominator gives three equal valuations with even sum, and otherwise at most one coordinate has positive valuation. At a root replace the zero coordinate by the product of the other two, and use ones at infinity. The sign at the smallest root at each embedding must be positive, also with these conventions. The product of the three coordinates is square.

Use the following **injectivity test**. Among triples of unit classes with square product and positive sign at the smallest root at each embedding, require that only the trivial triple have all $L=0$. This is automatic for invertible $L$. By the full rational two-descent criterion a point with all $L=0$ is then twice a global point. For the criterion see e.g. Silverman and Tate, *Rational Points on Elliptic Curves*, the two-descent argument, or use the explicit half formula below.

Choose a center $z_0$ and local parameter $h$ as follows.

| Case | $z_0$ | $h$ |
|---|---|---|
| $4\mid Q$ | $\infty$ | $1/z$ |
| even $P$ | whichever of $2,-2$ agrees with $z$ modulo 8 | $z-z_0$ |
| odd coefficients | $-c$ | $z-z_0$ |

Always $m=v_2(h)\ge2$ and in the middle row $m\ge3$. Neither $h=0$ nor a branch point is possible by the hypotheses on the ratio. There is a global point $C$ above the center. At infinity $u=1$, at $\pm2$ use the squares $2+\eta_i$ or the ratios of the $\pi_i$, and at $-c$ the quartic value is a square by construction. Both coordinates of $C$ are dyadic units, as are the three root differences from its abscissa.

## The one-digit calculation

For a nonzero point $T$ in the formal group at every dyadic place use $w=-X/Y$ and $v=w/2\bmod 2$. All three Kummer classes have $L=0$, since $w^2(X-e_i)\equiv1\bmod4$ by the equation. Thus $T=2H$ globally by the injectivity test. Put $R=rv^2,\ T'=tv^2$ in $B$.

Choose square roots $u_i^2=X(T)-e_i$ with product $-Y(T)$. The possible halves have coordinates
$$ X(H)-e_i=(u_i+u_j)(u_i+u_k),\quad \{i,j,k\}=\{0,1,2\}. $$
Indeed the line through $-T$ with slope $-\sum u_i$ meets the cubic at the candidate half with multiplicity two in addition to $-T$, by substitution. The four product-preserving sign choices give the four halves. This proves the divisibility criterion needed here.

Write $m_i=(1-u_i/u_0)/2$ locally. Each is integral since the ratio reduces to one. Write $i,j$ now for the residues of $m_1,m_2$. Then
$$ i^2+i=R,\qquad j^2+j=T'. $$
For example $m_1(1-m_1)=r/(4X(T))$. Define $D_r=L(r),D_t=L(t),D_s=L(r-t)$. The necessary first two local coordinates of the half are
$$
 x=R+T'+i^2D_r+j^2 D_t,\qquad
 y=T'+i^2(1+D_r)+(i+j)^2(1+D_s). \tag{1}
$$


For any ordered pair of roots take $l=(1+u_b/u_a)/2$ and $b_0=l-l^2=(e_b-e_a)/(4(X(T)-e_a))$. Then $L(b_0)=L(e_b-e_a)$ because the denominator is a square. The identity
$$ \sigma b_0-b_0^2=(\sigma l-l^2)(1-\sigma l-l^2)+2 b_0 l^2 $$
gives $L(l)=b_0+(1-l)^2 L(b_0)$ after division by $2l^2$ and reduction. Here first assume both $l$ and $1-l$ are units. If either is a nonunit, $b_0$ has positive even valuation, so the other factor is one modulo four. It has zero digit, and the nonunit factor has digit $L(b_0)$ by multiplicativity after stripping powers of two. This gives the same identity for either choice. In the unit calculation the factor $1-\sigma l-l^2$ reduces to one. Multiply the two sums in the half formula, dropping the square $(2u_a)^2$. This proves (1), including the changes by $L(-1)=1$.

Call the obstruction of $(R,T',i,j)$ the class of $(x,y,0)$ modulo the image of
$$
 (V,W)\longmapsto (L(V),L(W),\text{sign bit at the smallest root})
$$
on pairs of circular unit classes. The signs used at each embedding are $N(V),N(W),N(V)+N(W)$ for roots $0,r,t$ respectively. The image must have dimension $2d$ by our injectivity test. A global half forces zero obstruction. This is a binary linear map of the four inputs, since squaring is linear in $B$.

## Synchronizing the local choices

In $B$ set $A_v=1/(z_0-v)$ for a finite center, and $A_v=v$ at infinity. Put
$$
 S=\sum A_v,\qquad R_0=(A_a+A_b)(A_f+A_k),\qquad
 T_0=(A_a+A_k)(A_f+A_b).
$$
Write $D=dX/dh$ at the center and $Y_0=Y(C)$. Direct substitution gives $r(D/Y_0)^2=R_0$, $t(D/Y_0)^2=T_0$ modulo two, and
$$ (Y(A)/Y_0)^2=1+h\,S_*+O(h^2),\qquad S_*\bmod2=S. $$
The denominator contributes a fourth power, and at infinity we use the four factors $1-hv$. In particular $D$ is a unit.

Let $g$ count the places above two. Let $F=\ker(b\mapsto b^2+b)$ in $B$, the $g$ independent component bits. Define **torsion columns** as the obstructions of $(0,0,e,0),(0,0,0,e)$ for a basis $e$ of $F$ containing one. Constant columns vanish, as checked in the test. For $g>1$ require $S$ invertible. Set $I=(A_a+A_b)/S,\ J=(A_a+A_k)/S$. The **center columns** are the obstructions of
$$ e(R_0/S^2,T_0/S^2,I,J),\qquad e\in F $$
on the same basis. These solve the two equations because $I^2+I=R_0/S^2$ and likewise for $J$. The constant column must vanish, also checked computationally. For $g=1$ use no center columns.


### Deep case, $m\ge3$

Require the combined torsion and center columns to have rank $3(g-1)$. At each place $Y(A)/Y_0$ is congruent to one of $\pm1$ modulo four. Where it is $+1$, the slope of the line for $A-C$ has valuation $1-m$, so $w(A-C)$ has depth $m-1$ with leading residue $D/Y_0$. Indeed the slope is $(Y(A)+Y_0)/(X(A)-X(C))$, the new $X$ has leading term the slope squared, and $w$ has leading term its reciprocal. Where the sign is negative and $S$ is a unit, the numerator has valuation $m-1$ by the expansion of the square. The depth is one and the leading residue is $D/(Y_0 S)$. If there is only one place, choose the sign of $A$ to get the first case.

Thus $A-C$ is formal everywhere. Its half gives zero obstruction, a sum of center columns for the negative signs and torsion columns for the choices of roots. Independence modulo the constant columns forces all signs equal. After changing the global sign if needed we have a nonzero global formal point of uniform depth $m-1$ and leading residue $D/Y_0$.

At any common depth at least two there is a global half as before. In this case $(R,T')=(0,0)$, so the choices $i,j$ belong to $F$. Independence forces both constant. Changing global signs of the $u_i$ makes them both zero. The resulting half is formal everywhere since both factors $u_0+u_i$ have valuation $1-\text{depth}$ for $i=1,2$, giving abscissa valuation $2-2\,\text{depth}$. The depth drops by one, and the leading digit is unchanged by the integral formal group law $[2]w=2w+O(w^3)$ (no quadratic term since negation is $w\mapsto-w$). Iterate to depth one.

We now require that $(R_0,T_0)$ admit no solutions $i,j$, or that for one solution the obstruction lie outside the torsion span. This excludes all choices, contradicting the forced global half.

### Shallow case, $m=2$

This occurs only at infinity or for odd coefficients. Require $S$ invertible. The residue $b=(Y(A)/Y_0-1)/2\bmod2$ satisfies $b^2+b=S$ since $h/4$ is odd. If insoluble the case is excluded. Otherwise $1+b$ is a unit. The same slope argument gives depth one and pair
$$ (R,T')=(R_0,T_0)/(1+b)^2. $$
Changing $b$ by $e\in F$ changes the pair by $e(R_0,T_0)/S^2$, accounted for by the center columns, including the zero constant obstruction (for one place we may simply change the sign globally). Thus require insolubility for $i,j$ or an obstruction outside the combined span. This completes the criterion.


## A stronger statement for rational parameters

Let $A,B$ now denote relatively prime integers, $B>0$, and put
$$ F_p(A,B)=\prod_{i=1}^d(A-B\eta_i). $$
For the primes in the table below, the **complete list** of $z=A/B$ such that $F_p(A,B)$ is a square up to a factor in $\{1,-1,p,-p\}$ is as follows. The homogenization matters when $d$ is odd.

| Prime | Parameters |
|---|---|
| 13 | $-2,-3/2,-1,0,1,2$ |
| 23 | $-2,-1,-1/2,0,1,2$ |
| Other primes from 17 through 499 except $163,277,349,397,491$ | $-2,-1,0,1,2$ |

To see this, run the proof with $D_i=A-B\eta_i$. The norm condition gives the same parity statement since no prime dividing $B$ occurs and $D_i$ singles out one degree-one prime ideal at each divisor. Use the following twists $\lambda_i$ in place of $1+c\eta_i$, with $u$ their product on the chosen four traces. In every row $L(D_i)$ agrees with $L(\lambda_i)$ up to a constant bit by reduction modulo four. Test both bits against prefix and suffix signs as before. Each match must agree with the corresponding $\lambda_i$ up to that same sign, after absorbing the power of $\pi_i$ into the test. Thus $D_i=\delta\lambda_i\pi_i^e W_i^2$.

| Input | $\lambda_i$ | Center | Code |
|---|---|---|---|
| $4\mid B$ | $1$ | $\infty$ | 2 |
| $A\equiv2\bmod4$ | $1$ | matching $\pm2$ modulo 8 | 0 |
| $A,B$ odd | $1+c\eta_i,\ c\equiv-B/A\bmod4,\ c=\pm1$ | $-c$ | 1 or $-1$ |
| $4\mid A$ | $\eta_i$ | 0 | 3 |
| $B\equiv2\bmod4$, $p=13,23$ | $-k-2\eta_i$, $k=3,1$ respectively | $-k/2$ | 4 |

For the last input at other primes the initial test excludes every match. For code 3 the trace is a unit, and $L(\eta_i)=1/\eta_i^2$. For code 4 the norms at 13 and 23 are $-1$ and $47^2$ respectively. They follow by evaluating $1+\sum_{i=1}^d\eta_i$ with the recurrence $\eta_{i+1}=z\eta_i-\eta_{i-1}$ starting at $2,z$ and multiplying by $2^d$. Thus $\lambda_i$ has even valuations everywhere, including at 47 by uniqueness of the place dividing it. At that place we scale out the common even valuation of the three differences in the Kummer argument, just as at $p$. At the center use $z_0-v=(-k-2v)/2$. With $h=1/z+2/k$ the center is even in reciprocal coordinates, so the derivative and the four $A_v$ modulo two are exactly as at infinity. The product twist has $L(u)=S^2$ for both codes 3 and 4. In code 4 the negative signs occur at indices $j\le5,6$ respectively in the order of decreasing traces. Equivalently count the roots above $-k/2$ by the real cosine formula, or Sturm's theorem.

In each row $h$ vanishes exactly at the indicated center. For nonzero $h$ we have $m\ge2$, and only code 0 is automatically deep. Thus the digit calculation excludes all parameters except these centers. Conversely all centers work, since $F_p(\pm2,1)$ equals $p$ or $\pm1$, the traces and $1\pm\eta_i$ are units, and the special norms were just computed.

For Lucas sequences $z=s(P^2/Q-2)$ has denominator $|Q|$. The five integral centers force a torsion ratio. At 23 the extra center would require $P^2/Q=3/2$ or $5/2$, impossible in lowest terms. At 13 it gives $1/2$ or $7/2$. Exactly the first works, giving $(P,Q)=(\pm1,2)$ at index 13 with $U_{13}=-1$. In particular 26 is universal in the draft. At 11 we use just the original Lucas rows since $4\mid A$ is impossible there for an admissible Lucas parameter with odd denominator (the reduced numerator is odd or twice odd). We make no full rational classification at 11.

[Sampling](universal.md#why-one-position-gives-an-infinite-family) now gives the same witnesses for $2^a p^b$, $a\ge0,b\ge1$, for the successful primes. For 13 a stride $r>1$ cannot reproduce the exceptional second coefficient since $Q^r\ne2$. See also the [independent calculation at 13](thirteen.md).

## Reproduction and limits

Run `python3 rational_halves.py 499` and `python3 audit_rational_halves.py 499` and compare with [the output](halves.txt). The first uses the trace power basis, the second symmetric cyclic polynomials in $\zeta$ and a separate implementation of the linear systems. For the circular units the first computes
$$ L(E_j)=\sum_{m=1,3,\ldots,j-2}\eta_{m/2}/\eta_{j/2}, $$
where halving is modulo $p$. Indeed $\sigma E_j/E_j=\eta_{j/2}/\eta_{1/2}$ and multiplication by $\eta_{1/2}$ telescopes in the numerator of the digit. The negative signs are $\lfloor ji/p\rfloor\bmod2$ by the sine quotient. For differences use $L(a-b)=b/(a-b)$ modulo two. The audit instead squares signed sums directly and solves the binary equations along doubling cycles.

Read columns in code order $2,0,1,-1,3$ then 4 where present, deep then shallow except for code 0. A 1 means the first quartet of traces with indices $(1,2,3,4)$ suffices. The 3 at 17 uses $(1,2,3,6)$ in the extra rational row. A dash at 11 means that extra row remains unresolved here. A unit rank stop records failure of the first hypothesis, without any assertion of an exceptional Lucas sequence. For example at 163 the combined rank is 79 of 81. The descent applies at arbitrary prime size when the specified tests succeed. The computation does not prove those tests for all primes. A proof for all primes will need to handle square classes invisible to both digits and signs, or find a replacement for that step.

See [Lean scope](conjugates-lean.md) for the checked algebra, including the nonunit adjustment. For the formal group and Kummer background see Silverman, *The Arithmetic of Elliptic Curves*, Chapters IV and X. The proof and implementations need independent external review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, verification and writing.


## Why changing the quartet cannot fix the five stops

The initial combined rank condition is **equivalent to odd ordinary class number**. This diagnosis uses class field theory only for the converse. At prime conductor the displayed $E_j$ and $-1$ generate the real circular units by the sine quotient description, and their index in the real units is the ordinary class number (Washington, Chapter 8). Thus full rank forces odd class number as above.

Conversely suppose the class number is odd. The circular units then span the unit square classes. A unit $V$ invisible to both maps is totally positive and satisfies $\sigma V\equiv V^2\bmod4$. Applying $\sigma^{-1}$ makes $V$ a square modulo four. Consequently $K(\sqrt V)/K$ is unramified at every finite place and split at every real place. At two write $V=y^2+4b$ with $y$ a unit and use the separable reduction of $x^2-yx-b$. The Hilbert class field theorem for the ordinary class group rules out a nontrivial quadratic extension with these properties. Hence $V$ was square, proving injectivity and the rank claim.

This matters twice. Even if one could determine the initial twist another way, a formal point with vanishing local digits might have nontrivial Kummer coordinates in that same invisible group. Both uses of global squareness need replacement. In fact at even class number the Hilbert class field supplies an everywhere unramified, real-split quadratic extension. Its defining square class has even valuations, zero signs and zero digits after normalization (the unique local unramified quadratic extension at two can be generated by a square root of $1+4b$ with $x^2-x-b$ irreducible on reduction). Thus local digits and signs alone cannot distinguish *all* even-valuation classes. This does not show such a class occurs for these particular points.
