# One choice of square roots determines the first halves on all orbit curves

[Local equations](closed-orbit.md) · [Picard and disk arguments](automatic-samples.md) · [Lean identities](SharedHalves.lean)

**Paper result for review.** Assume the individual starting ratios are squares in the splitting field. Then even when the symmetry group has even order, the possible first-half torsion choices on different curves are constrained by a common system. There is no separate torsion variable for each orbit pair. This concerns the first global halves, including the shallow input. It does not by itself constrain an arbitrary later half of a different global point.

## 1. An algebraic half with specified square roots

Write $I$ for a set of $2h$ distinct roots $a_i$ in characteristic zero, $h\ge2$. Use the double cover $C:y^2=f(X)=\prod_i(X-a_i)$, the two infinities distinguished by $y/X^h=\pm1$, and $D=[\infty^--\infty^+]$. Take $t\ne0$ and choices
$$
            r_i^2=1-ta_i\ne0,\quad v=\prod_i r_i,\quad
            P_t=(1/t,v/t^h).
$$
Set
$$
          \prod_i(z+r_i)=E(z^2)+zO(z^2),\qquad w=1-tX.
$$
The polynomial $E$ is monic of degree $h$ and $O$ has degree $d\le h-1$. The identity
$$
                   t^{2h} f(X)=E(w)^2-wO(w)^2
$$
follows by multiplying the expressions at $z$ and $-z$. Also
$$
                   O(r_i^2)=\prod_{l\ne i}(r_i+r_l)\ne0,             \tag{1}
$$
by evaluating at $r_i$ and $-r_i$. Thus $O$ is nonzero and its roots avoid the branch abscissae in the $w$ coordinate.

Above each root of $O(w)$ take the point with $t^h y=E(w)$, with its multiplicity in $O$. Write $W$ for their sum and $\epsilon=(-1)^h$. Include the possible degree drop by setting
$$
                    \bar W=W+(h-1-d)\infty^\epsilon.
$$
Then
$$
 \operatorname{div}(t^h y-E(w))
   =P_t+2\bar W-h\infty^{-\epsilon}-(h-1)\infty^\epsilon .
$$
Indeed the product with $t^h y+E(w)$ equals $-wO(w)^2$, and the two factors have disjoint finite zeros by (1) and $E(0)=v\ne0$. This also handles $O(0)=0$ by adding the two multiplicities at $P_t$. At $\infty^{-\epsilon}$ the leading terms give pole order $h$. At the other infinity the signed pole order is $2d+1-h$ by the product identity.

The total coefficient of $\infty^-$ in the displayed fixed pole part is $2\lfloor h/2\rfloor$. Consequently
$$
 Y=\lfloor h/2\rfloor D-[\bar W-(h-1)\infty^+],
             \qquad 2Y=[P_t-\infty^+] .                            \tag{2}
$$
Changing all $r_i$ to their negatives fixes $E$ and negates $O$, preserving $Y$. The construction is also invariant under reordering. Thus it descends whenever the Galois action on the roots and their square roots is simultaneous permutation up to a common sign.

At any two indices $i,j$ the pairwise Kummer class of $Y$ is represented by
$$
              O(r_i^2)/O(r_j^2)
                   =\frac{\prod_{l\ne i}(r_i+r_l)}
                          {\prod_{l\ne j}(r_j+r_l)}.                \tag{3}
$$
Indeed $(X-a_i)/(X-a_j)$ is 1 at both infinities, and its product on $W$ is the ratio of $O(1-tX)$ evaluated at $a_i,a_j$. Inverting has no effect modulo squares. If the individual square roots require a common quadratic extension, scale them to elements of the base splitting field before using the product ratio in (3). The ratio is unchanged.

### Marking the half at the positive endpoint

Along the choice of roots tending to $+1$ as $t\to0$, the half (2) tends to zero. To check this, at $t=0$ the defining product is $(1+z)^{2h}$. The $h-1$ simple roots of its odd part $O_0(w)$ are
$$
            w=z^2,\quad \xi=(1+z)/(1-z),\quad
                 \xi^{2h}=1,\quad \xi\notin\{1,-1\},
$$
counting inverse pairs of $\xi$ once. These are distinct and different from 1. The ordinate at the limiting infinity is
$$
                E_0(w)/(1-w)^h=\xi^h.
$$
Exactly $\lfloor h/2\rfloor$ inverse pairs give negative sign, so the two terms of (2) cancel in the limit.

For use on a whole dyadic disk, the divisor construction varies analytically. Away from $t=0$ take the projective zeros of $O(1-tX)$ homogenized to degree $h-1$. This finite flat divisor maps to the curve by $y=E(w)/t^h$, with the regular expression $y/X^h=E(w)/(tX)^h$ near infinity. It gives the stated multiplicity at $\infty^\epsilon$ if the degree drops. At $t=0$ use the simple roots just described with coordinates $1/X=t/(1-w)$ and $y/X^h=E(w)/(1-w)^h$. These formulas define the class through collisions as well by taking the associated effective divisor, equivalently its point in the symmetric power of the smooth generic curve.

## 2. A uniform pair digit

Work over a dyadic splitting field unramified over $\mathbb Q_2$. Assume the roots integral and distinct modulo two. Take $t$ rational with $m=v_2(t)\ge2$, put $\lambda=t/4$, and use $s_i=r_i$ or a common rescaling of them to elements of the splitting field with $s_i\equiv1\bmod2$. In the application $s_i^2=(1-ta_i)/P$ with $P\equiv1\bmod4$ a common dyadic unit. Put
$$
 b_i=(s_i-1)/2\bmod2,\qquad D_{ij}=L(a_i-a_j),\quad D_{ii}=0,
 \qquad Z_i(b)=b_i+\sum_j D_{ij}(b_i+b_j)^2 .
$$
Here $L$ is the Frobenius digit of [the local calculation](closed-orbit.md), using the unit part when necessary. The pair digit in (3) is
$$
                     Z_i(b)+Z_j(b)+\lambda(a_i+a_j).                \tag{4}
$$

Indeed the [edge identity](joint-radical.md) gives, for $i\ne l$,
$$
 L((s_i+s_l)/2)=b_i^2+(b_i+b_l)^2(D_{li}+L(\lambda))
                           +C_{il},
$$
where $C_{il}=a_i+a_l$ if $m=2$, $(a_i+a_l)^2$ if $m=3$, and zero otherwise. The common $P$ has digit zero. For the extra bit at $m=3$, one of $(s_i+s_l)/2,(s_i-s_l)/2$ has valuation one and the other is a unit reducing to 1. The former contributes the square of $a_i+a_l$ under the unnormalized $\delta$, which accounts for the correction. At $m\ge4$ the nonunit has valuation at least two. The valuation of the ratio in (3) is even: the nonunit factors occur for opposite signs when $m\ge3$ and the two endpoint counts have the same parity since the list length is even.

Sum over $l\ne i$ and take the difference between the two rows. The $C_{il}$ row sums are independent of $i$ because the list length is even. So are $\sum_{l\ne i}(b_i+b_l)^2=(\sum b_l)^2$ and its multiple by $L(\lambda)$. Replace $D_{li}$ by $D_{il}+1$ using the same cancellation. What remains in row $i$ is $b_i^2+\sum_l D_{il}(b_i+b_l)^2$. Now $b_i^2+b_i=\lambda a_i$ up to a common term by the equation for $s_i^2$. This gives (4) and explains the shallow extra term. A common shift of all $b_i$ never changes (4).

To compare with the [local Artin–Schreier equations](closed-orbit.md), let $S=\sum a_i$ and $z=\sum b_i$ in the residue field. Use $u=z/S$ where $S\ne0$ and $u=\lambda$ elsewhere. Then $u+Su^2=\lambda$ and $C_i=b_i+ua_i$ satisfies
$$
 C_i^2+C_i=u^2(Sa_i+a_i^2)+\text{common term},\qquad
 Z_i(C)= Z_i(b)+\lambda a_i+u^2\sum_l(\delta a_l+a_l^2).
$$
For the second identity use
$\sum_l D_{il}(a_i+a_l)^2=\sum_l(\delta a_l+a_l^2)+Sa_i$.
The [Lean file](SharedHalves.lean) verifies the row sum, shift, Artin–Schreier identity and sum of the corrected digits.

## 3. Sharing the weights, including even symmetry groups

Let $K/\mathbb Q$ be abelian and unramified at two. Let $G$ be a subgroup acting on a starting list $a_i=i(a_1)$ indexed by $i\in G$, and write $\beta_i=1-ta_i$ with $t\in4\mathbb Z_2\cap\mathbb Q$. Assume the $\beta_i$ are nonzero with **all ratios square in $K$**. Let $J$ be the odd part of $G$, $j=|J|$, and put
$$
          P=\prod_{\tau\in J}\beta_\tau,\qquad
          s=\sum_{\tau\in J} a_\tau\bmod2,\qquad B=\mathcal O_K/2.
$$
Take $\alpha^2=\beta_1/P$. This square root exists in $K$ since $j$ is odd. Choose its unique sign satisfying
$$
                 N_J(\alpha)=P^{(1-j)/2}.
$$
For each coset $k\in G/J$ take $d_k^2=k(P)/P$ in $K^J$, with $d_1=1$. These exist by odd descent. For $i\in k$ put
$$
                  \alpha_i=d_k\,i(\alpha).
$$
Then $\alpha_i^2=\beta_i/P$ and the entire list is $J$-equivariant. Write $\lambda=t/4\bmod2$, $A(x)=x^2+x$, and
$$
 b=(\alpha-1)/2\bmod2,\qquad \epsilon_k=(d_k-1)/2\bmod2.
$$
All the roots reduce to 1. The necessary equations are
$$
 \begin{aligned}
  b&\in e_J B,& A(b)&=\lambda(a_1+s),\\
  \epsilon_k&\in B^J,& A(\epsilon_k)&=\lambda(k s+s),\\
  b_i&=(\alpha_i-1)/2\bmod2=i(b)+\epsilon_k .
 \end{aligned}                                                        \tag{5}
$$
Indeed the norm normalization forces $\sum_{\tau\in J}\tau b=0$ since $P\equiv1\bmod4$. The other equations follow by expansion modulo eight.

For **any** odd $H\le J$ and any two distinct $H$-cosets forming $I$, the coordinates $r_i=\alpha_i\sqrt P$ for $i\in I$ are equivariant up to simultaneous sign over $K^H$. The ordinate is $P^h\prod_{i\in I}\alpha_i$. By equivariance of §1, this particular half is global over $K^H$. Its digits must pass the global comparison test whenever the hypotheses of [the global reduction](closed-orbit.md#4-applying-the-result-to-lucas-failures) hold for that curve.

Thus on each such curve compute
$$
              e_H\big(Z_i(b_\bullet)+\lambda a_i\big)
$$
on the two representatives and impose zero sign mismatch, **without adding any other torsion choices**. The pair differences are unchanged by this projection: the sum of the unprojected entries is zero since $\sum b_i=z$, $A(z)=\lambda S$ and $\sum Z_i(b_\bullet)=z+z^2$ by $D_{ij}+D_{ji}=1$. The actual branch bit at deep input, or the root digit of the ordinate at shallow input, is $z=\sum_{i\in I} b_i$. No additional branch variable occurs either. All of these equations are linear over the binary field for fixed $\lambda$, with known constant terms.

**Cost when the quotient is cyclic.** If $G/J=\langle\gamma\rangle$ has order $m>1$, choose $d=d_\gamma$ and take $d_{\gamma^n}=\prod_{l=0}^{n-1}\gamma^l d$ for $0\le n<m$. Only $\epsilon=\epsilon_\gamma$ is needed, with
$$
 \epsilon_{\gamma^n}=\sum_{l<n}\gamma^l\epsilon,\qquad
                   \sum_{l<m}\gamma^l\epsilon\in\{0,1\}.
$$
The last condition holds because the product over the full cycle squares to 1. Since $B=e_J B\oplus B^J$, the unknowns $b,\epsilon$ can be stored in a single $w=b+\epsilon\in B$, with
$$
                 A(w)=\lambda(a_1+\gamma s).
$$
In particular the residual ambiguity before the sign tests is at most one binary variable per dyadic place of $K$, **for all curves together**. For trivial quotient only $b$ is needed. When the quotient has multiple generators one may take one root $d$ per generator and use the product rule along a fixed word for each coset. Comparing two words for the same coset gives a quotient in $\{1,-1\}$ and hence only a common bit between the two digit sums. This includes the norm and commutator constraints. The argument does not assume that the $d_k$ themselves satisfy an exact cocycle relation.

For $G=J$ the orbit-level sign parameters of [the earlier joint test](closed-orbit.md#5-a-global-restriction-on-branches-shared-by-different-curves) are obtained by summing the individual $b_i$ over the relevant orbit. Here the same vector also determines the torsion part of the first half. In particular for a deep input a forced zero list on one curve, or a list constant across all its roots at each place, puts its marked half in $\mathcal F_1$ locally: in that case all signs agree with the positive analytic lift up to simultaneous negation. Indeed on $t\in8\mathcal O$ the analytic square roots congruent to 1 modulo four give a marked lift through zero. Its class agrees with the formal half on this disk by analytic continuation, since both double to the same class and their difference is constant 2-torsion. This does not prove that subsequent halves are formal. For that step one can still use the separate torsion-detection test.

## Proof boundary

The finite ring identities are formalized. The divisor construction, its analytic extension and the global simultaneous constraints are paper arguments. Insolubility of these simultaneous conditions suffices, but no claim of uniform insolubility or of extension to arbitrary later halvings is made.
