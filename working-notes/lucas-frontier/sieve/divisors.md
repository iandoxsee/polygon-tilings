# A test from every divisor of a neighbouring quotient

**Proof draft for independent review.** Take primes $5\le p<q$ with $q\equiv\sigma\bmod p$, $\sigma=\pm1$. We study the [common cutoff](cubic-collision.md#1-two-projections-and-a-common-cutoff) $0\le K\le(pq-1)/2$ in the absence of an odd old valuation. Write
$$
                J=\lfloor K/q\rfloor,\qquad t=K\bmod p,\qquad D=\min(t,p-1-t).
$$
Our target is $D=J$. This was the job of the smaller-prime test in [the two neighbours](twice-neighbors.md) and [four times a prime](fourfold.md). We give a sufficient condition involving the cutoff itself. We do not assume a signature rank, period or inversion condition at either prime.

**Claim.** For any positive divisor $b$ of $(q-\sigma)/p$, put
$$
              R=\lfloor bK/q\rfloor,\qquad v=R\bmod p,\qquad d=\min(v,p-1-v).
$$
If $d>0$ and $p>6d^4$, then $D=J$. For interior endpoints $0<t,T<p-1$ we also get $t=J$ for $\sigma=1$ and $t=p-1-J$ for $\sigma=-1$, with $T$ the respective target. Each divisor supplies a sample of the cutoff. The test is silent when $d=0$.

**Inputs.** Set $m=pq$ and $S=\{x:1\le x\le K,\ (x,m)=1\}$. We need the following hypotheses.
* $|S|$ is even, and $\sum_{x\in S}\lfloor ux/m\rfloor$ is even for every positive odd unit $u$ modulo $m$.
* For the projection $Y=f_D+f_J$ on opposite pairs modulo $p$, all translated sine signatures have zero inner product with $Y$ modulo two. Here $f_j$ selects the first $j$ pairs.

These are necessary for failure of the witness conclusion for $U_{n+2}=PU_{n+1}-QU_n$, $U_0=0,U_1=1$, coprime nonzero $P,Q$, $Q\equiv2\bmod4$, at $n=2^c p^a q^f$, $a,f\ge1$, $c\ge0$, in the remaining complex cases of the [common cutoff argument](cubic-collision.md#1-two-projections-and-a-common-cutoff) when the old valuation is even. Use [whole-group overlap](comparable.md#1-two-consequences-of-a-missing-witness) at the identity, [whole-group sine signatures](third-cutoff.md#1-the-exact-obstruction), and the lower sine comparison at $p$. The upper signs can be complemented and rescaled as in those proofs. A witness here is a prime outside $P^2-4Q$ first dividing the sequence at that index to odd valuation. The claim constrains a hypothetical failure, without excluding every possible cutoff.

![Each jump belongs to one of the two interval endpoints.](divisors.svg)

## 1. Cancelling the multiples of the larger prime

Use $u=jq+b$ with $j>0$ of the required parity, omitting the classes $0,-b/q$ modulo $p$. The sum of $\lfloor jx/p\rfloor$ over $S$ has fixed parity. For odd $j$ it is zero by the lower sine equation, since the signature depends only on $x$ up to sign modulo $p$. For even $j$ add $p$ to $j$, changing the sum by $\sum_{x\in S}x$, a fixed quantity.

The correction to each floor counts positive $z$ with $zq<bx$ and $jx\equiv-z\bmod p$. Equality at the upper bound cannot occur since $q\nmid bx$. Put $a=-1/j\bmod p$. Consequently the following count has constant parity over nonzero $a$ except possibly $q/b$ when $p\nmid b$:
$$
    \sum_{1\le z\le R,\ p\nmid z}\#\{x\in S:zq/b<x\le K,\ x\equiv az\bmod p\}. \tag{1}
$$
To count before deleting multiples of $q$, put $l=\lfloor z/b\rfloor$, $y=az\bmod p$ in $[1,p-1]$. Up to a bit independent of $a$, the summand is
$$
              [y\le t]+[y\le\lfloor zq/b\rfloor\bmod p].
$$
We must also toggle the positions $y=iq\bmod p$ with $l<i\le J$. As $l\le J\le(p-1)/2$, these have no repetitions.

* For $\sigma=1$, $q=bpA+1$ gives $\lfloor zq/b\rfloor\equiv l\bmod p$. Toggling $l+1,\ldots,J$ extends the second prefix to $J$.
* For $\sigma=-1$, $q=bpA-1$ gives $\lfloor zq/b\rfloor\equiv-\lceil z/b\rceil\bmod p$. Toggling $p-J,\ldots,p-l-1$ leaves the prefix through $p-1-J$, with one extra position $p-l$ when $b\mid z$. This last position requires $az\equiv-z/b\bmod p$ with $p\nmid z$, hence the omitted multiplier $a=q/b$. If $p\mid b$ this extra case never arises.

Thus, for $T=J$ or $p-1-J$ respectively and $W(y)=[1\le y\le t]+[1\le y\le T]$ on residues, the sum $C(a)=\sum_{z=1}^R W(az)$ is constant modulo two off at most one nonzero multiplier. **That exception disappears for $C$.** Indeed $W(y)+W(-y)=Y(y)$ on nonzero residues. Thus $W$, and hence $C$, pairs to zero with all translates of the symmetric middle-third bit $B(y)=[p/3<y<2p/3]$ by the lower sine condition. The constant word does too by reflection. A single point cannot have this property because $B$ is nonempty. This argument extends the constancy of $C$, without asserting (1) at its omitted multiplier.

Complete blocks of $p$ values of $z$ contribute a constant. Replacing a prefix longer than half by its omitted elements, and replacing $a$ by $-a$, therefore shows
$$
                \sum_{i=1}^d W(ia)\quad\text{constant modulo two for }a\ne0. \tag{2}
$$

## 2. A short sum of dilates

We first handle $W$ whose endpoints include zero or $p-1$. For $t$ or $T$ in $\{0,p-1\}$ the lower middle-third test and [the dyadic prefix theorem](dyadic.md#the-interval-theorem) force $D,J$ both in $\{0,(p-1)/2\}$. They agree by the odd-weight signature. At this boundary the claim is only $D=J$.

Otherwise write $A=\min(t,T)$, $B=\max(t,T)$ and suppose $0<A<B<p-1$. The word $W$ selects $A<y\le B$. Subtracting (2) at successive $a$ on the whole circle gives an even multiset of jumps
$$
         (A-j)/i,\quad(B-j)/i\qquad (1\le i\le d,\ 0\le j<i). \tag{3}
$$
Include $0,-1$ once each if the constant in (2) is one, since the sum at zero is zero. Indeed increasing $a$ by one advances $ia$ by $i$ unit steps and these are exactly the two possible boundaries. The bound on $p$ ensures $d<p$.

Pair equal jumps and regard $A,B,1$ as three formal coordinates. Clearing denominators in any paired equality gives an integral row of absolute entries at most $d,d,d^2$ respectively, including pairs with either extra point. Every square minor has magnitude at most $6d^4<p$. Thus nonzero minors stay nonzero modulo $p$. Quotient the rational vector space by the row span. Every integral vector killed there reduces to zero modulo $p$ by Cramer's rule with a nonzero pivot minor. In particular the step $1$ stays nonzero and both endpoint vectors are nonzero and distinct. Embed the quotient additively in the reals by a rational linear injection taking the step to 1. This preserves every paired equality in (3).

In this real list let $M$ be the larger of the two embedded endpoints. If $M>0$ the largest jump from (3) is $M$, occurring just once at $i=1$ and unequal to either extra point. If $M<0$ no jump is zero, so the extra points cannot have been included. Now the largest jump is $M/d$, again unique. Both contradict the pairing. This proves the claim with the stated boundary qualification.

## 3. The exceptional smaller prime 29

At arbitrary $q\bmod p$ use (1) with $b=1$, without requiring $b\mid(q-\sigma)/p$. Its derivation used only $q\nmid b$. The function
$$
 \sum_{z=1}^{J}\left([az\bmod p\le t]+[az\bmod p\le qz\bmod p]
        +\sum_{l=z+1}^J[az\equiv lq\bmod p]\right)
$$
must be constant modulo two for $a\ne0,q\bmod p$. Here the lower projection is $f_D(x)+f_J(x/q)$.

For $p=29$ the [finite all-directions proof](six-symmetries.md#5-removing-the-test-at-small-primes-for-every-direction) left a nonzero projection only at $q\equiv\pm12$, $D=J=4$. The displayed function takes both values in all four combinations of those two residues with $t=4,24$. Thus these cases too give zero projection for every larger $q$. This conclusion removes the exception from the **projection**. The subsequent short-list argument has its own size conditions.

[The checks](audit_divisors.py) make 16,588 direct slope comparisons and 76,413 interval checks. They enumerate the exceptions and verify the formula and the reductions on small examples. The proofs are on paper and depend on the linked arithmetic inputs. Ian Doxsee used Astra 6.3 extensively.

[JumpExtreme.lean](JumpExtreme.lean) formalizes the last real-order contradiction in §2, given the partners of the original jumps and the partner of zero when the corrections occur. Lean 4.24.0 reports only propext, Classical.choice and Quot.sound. The lifting and arithmetic inputs remain on paper. From working-notes/lean run

~~~sh
lake env lean ../lucas-frontier/sieve/JumpExtreme.lean
~~~
