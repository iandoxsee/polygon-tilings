# Keeping one repeated prime and arbitrary additional simple primes

[Prime-power criterion](linear-orbits.md) · [At three and five](linear-three.md) · [Divisor-level tests](squarefree-linear.md)

**Research draft.** This combines the additional tests with the odd-character argument. Take $N=q^a m$, $a\ge2$, $m$ odd and squarefree, $q\nmid m$. Assume $q=3,5$ or $q\equiv3\bmod4$ with $(q-1)/2$ an odd prime power. Use the full-list or reduced short-list level $E$ from [the prime-power calculation](linear-three.md) and put $H_0=E q^a$, $H=H_0m$. Let $t$ be the largest power of two dividing $q-1$.

**Claim.** At a failure with $b>30$, $D>1$, there is a divisor $d>1$ of $D$ and a sign $\epsilon$ such that
$$
 d\equiv\epsilon\pmod{H_0},\qquad
 \epsilon d\text{ has odd order modulo every }p\mid m
                    \text{ with }p^t\not\equiv1\bmod q^a.
$$
Thus if every $p\mid m$ passes that inequality and $p-1$ is a power of two, the sharp bound $b\le c_*(D+1)$ holds. Indeed $d\equiv\epsilon\bmod H$, and for $E=1$ the same holds modulo $2H$ by parity. For example this covers $N=3^a\cdot5\cdot17$ for every $a\ge3$ with any residual $D$, however many primes it has. For fixed $m$ the inequalities hold automatically for all sufficiently large $a$.

## 1. Restoring the simple prime coordinates

Use $V_h$ in [the divisor calculation](squarefree-linear.md) for all $h\mid m$. Only the common-bit conclusion is needed, so $D>1$ suffices. Exactly the primes in $h$ are dropped. At every order $q^a m'$ with $m'\mid m$, the Fourier filter of [Joint bound §2](joint-bound.md) gives
$$
                  B_k(x)=B_k(x\zeta_q)
$$
for all primitive $x$ of that order, since there is only one repeated prime. A generator of the order-$q$ group is as good as any other. Reducing short lists by Frobenius gives the same invariance. Thus for each primitive $q^a$th root $x_0$ the identity at $x_0 y$ holds for **all** $m$th roots $y$.

Expand $B_k$ as in [the prime-power calculation](linear-three.md), with exponents $r=k+Ei$ and coefficients $G_H(r)$. Sum $x_0^j B_k(x_0 y)$ over primitive $x_0$ for $q\nmid j$. Invariance makes the sum zero. Fourier inversion in $y$ separates every residue $r\bmod m$. For fixed such residue the Ramanujan sum retains the $q-1$ entries where $r+j$ is a nonzero multiple of $q^{a-1}$ modulo $q^a$. Varying $j$ by multiples of $q^{a-1}$ shows all $q$ entries equal. The step is now $H/q$, and $r$ need only avoid $q$, with the dyadic restriction when present.

It follows, by the identical floor conversion on units, that
$$
             \prod_{p\mid D}(1+T_p) w_H=0,\qquad
 w_H=Ju_H,\quad u_H(v)=\lfloor v/H\rfloor\bmod2 .
$$
Here $J$ adds the sum over the order-$q$ subgroup of the principal units, trivial on the other components. The same conclusion holds with any subset of the simple primes dropped. Keep only the primes passing the inequality in the claim, renaming their product $m$.

## 2. Summing over a new prime

When $H=pH'$ with $p\mid m$, summing $w_H$ over the unit lifts of an argument modulo $2H'$ gives
$$
                       (1+T_{p^{-1}})w_{H'} .
$$
Indeed before applying $J$, sum over all $v+2H'i$ for $0\le i<p$. The residues $2i\bmod p$ run through a full set, giving $\lfloor v/H'\rfloor+(p-1)/2$ as the integer sum of floors. The omitted multiple of $p$ contributes $u_{H'}(p^{-1}v)$. The constant disappears under $J$, which commutes with projection. These are precisely the fibers modulo signs after fixing a base representative, also for odd $H$ via odd lifts.

Write $G_H=(\mathbb Z/H)^\times/\{\pm1\}$. Its projection to $G_{H_0}$ splits by choosing the representative whose $q$-component is in the odd-order subgroup for $q\equiv3\bmod4$. For $q=5$ one need not choose a splitting. In either case the kernel is the product of the unit groups at the additional primes. Write $G_H=O\times T$ for the odd and 2-primary parts.

Take a faithful odd-component character at $H_0$ supplied by the earlier criterion and pull it back to $O$. Its component of $w_H$ has nonzero augmentation in the group algebra of $T$. Indeed summing over the kernel first gives the product of the displayed differences on $w_{H_0}$. Each is a unit on the selected component because $p^t\not\equiv1\bmod q^a$ gives a nonidentity odd component at $H_0$. The sum over the base 2-primary group therefore remains nonzero on that character. Equivalently this is the nonzero character-weighted sum over all of $G_H$, by summation in fibers.

The regular-module proof of [the criterion](linear-orbits.md) now applies with this possibly nonfaithful character. The factors with nonidentity character are units. The remaining factors act as elements of $T$ in their translation terms. Cancellation at the identity gives a nonempty subset product $d$ trivial on the character and with trivial 2-primary component in $G_H$. Its projection to $G_{H_0}$ is the identity by faithfulness there. In the kernel the class represented by $\epsilon d$ therefore has odd order. This proves the claim.
