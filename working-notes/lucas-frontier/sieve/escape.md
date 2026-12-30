# What would infinitely many failures look like?

**Proof drafts with conditional Lean checks.** Fix coprime nonzero integers $P,Q$ with distinct characteristic roots of nontorsion ratio. Take $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. At a failure there is no prime outside $P^2-4Q$ first dividing at $n$ to an odd power. [Granville, §7](https://arxiv.org/abs/1212.6306) asks whether there are only finitely many such indices for each sequence.

The [real-root proof](squareful-real.md) and [nonreal proof](squareful-complex.md) use the same idea. Group the factors according to the largest index prime. If a witness is missing, unit signs produce many products which are squares. A difference along Frobenius pairs up the local signs at a prime dividing $Q$. We can do this at all those primes together and still use only about half the factors. That reduces the degree in an approximation to the square root.

![What passes the real-root threshold](singleton.svg)

Here and below $m=\operatorname{rad}(n)$ is the product of the distinct index primes and $t=n/m$. The figure tests $t\ge\varphi(m)$ alone. A failed test says nothing about the actual presence of a witness.

**Subsequent improvement.** The [sparse product bound](sparse-products.md) reduces the list of 54 in §2 to three at the half threshold. For indices divisible by three the [quadratic norm argument](three-sign.md) removes the remaining cases at this threshold. The earlier counts below record the two original tests.

## 1. How much repetition can a failure contain?

Group the primes of $n$ according to their exponents and write
$$
 n=u h^2 b,\quad u=\prod_{p\parallel n}p,\quad
 h=\prod_{p^2\mid n}p,\quad b=\prod_{p^e\parallel n,\ e\ge3}p^{e-2}.
$$
The products are over primes. Thus $m=uh$ and $t=hb$.

**Real roots.** The proposed threshold one implies that at every sufficiently large failure
$$
              hb<\varphi(u)\varphi(h),\qquad
              b<\varphi(u),\qquad u\ge3 .
$$
The last two follow from $\varphi(h)\le h$, $b\ge1$ and $\varphi(1)=\varphi(2)=1$. In particular **at least one odd prime must occur exactly once**. Every additional copy beyond two costs a factor of that prime in $b$. For example at $u=3$ we need $b=1$ and $h<2\varphi(h)$, so every repeated exponent is two and $h$ must be odd. The same conclusions hold in the complex range below.

**Nonreal roots with even $PQ$ or $3\mid t$.** On any infinite family of such failures the stronger bound is
$$
           \limsup\frac{hb}{\varphi(u)\varphi(h)}\le\frac1{4\log_2 Q}.
$$
Indeed any larger fixed ratio is eventually covered by the complex draft. Thus when $u$ is fixed, $4\log_2 Q\le\varphi(u)$ is necessary. In particular $u=3$ is impossible here. When $PQ$ is odd and $3\nmid t$, the same proof leaves an unresolved local square class.

## 2. A coefficient bound for fixed singleton primes

For real roots put $W=\log_2\max(|a|,|b'|)$ for the characteristic roots $a,b'$, and $L=\log_2|Q|$. Fix $0<c\le1$. If infinitely many failures satisfy $t\ge c\varphi(m)$, then
$$
             W<\frac{(1+1/\sqrt2)^2}{c}<\frac{3}{c}.
$$
Indeed odd coefficients and $Q\equiv2\bmod4$ are already covered by the theorems cited in [§1](squareful-real.md#1-the-square-products). For $|Q|>1$ the split estimate in [§6](squareful-real.md#6-how-far-below-one-can-the-constant-go) implies $cL^2<W$ using $1-\sqrt{1-x^2}>x^2/2$ at $x=L/(2W)$. For $|Q|=1$ this inequality is automatic. If $W>L$, the roots are irrational and the whole-polynomial estimate of [§5](squareful-real.md#5-why-there-is-no-gap-between-the-tests) gives $2c(W-L)^2<W$. This last inequality with $(W-L)_+$ in place of $W-L$ holds in either case. Here the unsplit test uses the [real return argument](return-rank.md) and [reciprocal estimate](reciprocal.md#7-any-number-of-prime-factors) at the lower ratio $c$. Adding the bounds for $L$ and $(W-L)_+$ gives $W<\sqrt{W/c}(1+1/\sqrt2)$ as claimed.

For any fixed $u$, take $c=1/\varphi(u)$ since $hb\ge\varphi(h)$. Only **finitely many coefficient pairs** can then have infinitely many real-root failures with that $u$, since $|P|\le 2^{1+W}$ and $|Q|\le 2^{2W}$. This bounds the coefficients. The size of the last failing index remains uncontrolled. It gives no single cutoff valid for the other infinitely many pairs. The troublesome case in Granville's question is precisely that one fixed pair might remain exceptional.

### Only 54 real-root pairs remain in the test at half the threshold

Take $c=1/2$. This covers the shape $3p^2$ for $p>3$, since $t=p$ and $\varphi(m)=2(p-1)$. More generally $u=3$ always gives $t\ge\varphi(m)/2$. The coefficient bound gives $W<6$, hence $|P|<128$. Using the tighter displayed bound gives $L^2<2W<6+4\sqrt2<35/3$. Thus $|Q|\le10$, because $11^7>2^{24}$ and $(24/7)^2>35/3$. In the range $W>1/2$ the two necessary conditions with the radicals retained become
$$
              L^2\le 2W-1/4,\qquad
              (W-L)_+^2\le W-1/4 .
$$
These follow by isolating the square root and squaring in §§4–5 of the real proof with $H/D$ reduced by a factor two. When $L=0$ the first condition is automatic, and when $W\le L$ the second is automatic. The lower bound $W>1/2$ follows from $a^2>|Q|$ for $|Q|\ge2$ and directly from the quadratic formula for $|Q|=1$.

[Exact rational interval arithmetic](singleton_audit.py) leaves 56 normalized pairs after these inequalities, coprimality, the discriminant sign and the two existing theorems for odd coefficients and for $Q\equiv2\bmod4$. Two pairs have integral roots of absolute values 3 and 1. Both unsplit gaps are $1/2$, so the original reciprocal bound with $W=\log_2 3$ excludes those pairs too. This leaves [54 candidates](singleton-pairs.txt) for $(|P|,Q)$. For every other fixed admissible real pair, **all sufficiently large indices with $t\ge\varphi(m)/2$ work**, including $3p^2$. A listed pair need not have even one failure. The count only measures the two tests here.

To reproduce, run **python3 singleton_audit.py**. It encloses the root by integer square roots, reduces positive logarithms to $[1,2]$ and bounds the remainder of $2\operatorname{arctanh}((x-1)/(x+1))$ by a geometric series. For example $(25,8)$ is retained. Rounding $W$ to three decimals would place it on the first boundary.

## 3. Two ways primes can grow

The earlier [fixed-support and fixed-cofactor estimates](free-prime.md) imply that across arbitrarily late failures both the largest prime $p$ and $n/p$ go to infinity. In fact we may select a subsequence where each exceeds the entire preceding index. In the real case, writing $n=Mp^a$ with $p\nmid M$, there are two possibilities, which may coexist.

* Infinitely many failures have one fixed $M$ and $a=2$. Then $M/\operatorname{rad}(M)<\varphi(\operatorname{rad}(M))$ by the threshold one result. Also §2 applies with the singleton primes of $M$.
* Both $M$ and $p$ grow without bound together. The constraint in §1 continues to hold with arbitrarily many prime factors.

Indeed a bounded $M$ leaves finitely many choices, $a=1$ is excluded eventually for each by the cofactor estimate, and $a\ge3$ forces $n\ge\operatorname{rad}(n)^2$ for large $p$. At $3p^2$ the first branch has at most the 54 candidates above. The second contains the difficult squarefree case of two comparable primes. For nonreal roots a separate [sign projection argument](rigid.md) forces large deficiencies on particular characters under its hypotheses, including some squarefree cases.

## 4. Verification

[Escape.lean](Escape.lean) proves **escape_sequence** and **square_or_escape** with the fixed-support, moving-prime and, for the second result, large-repeat bounds as explicit assumptions. **singleton_bound** derives the inequalities in §1 from **TotientTail** and a supplied factorization. The recurrence convention in Lean is $C=-Q$. [NarrowSigns.lean](NarrowSigns.lean) checks the two sign operations described in the complex proof under algebraic hypotheses. Neither file proves the analytic or class-field inputs. Run **bash verify_escape.sh** in this directory. The [Lean 4.24.0 log](escape-lean.txt) records the axioms.

The binary checks in **audit_frobenius_signs.py** tested 370 combinations of a prime and a set of coefficient primes, including both parities of the group order. They enumerated 376,668 vectors across the small nonzero spaces and checked the two row formulas, invariant forms and the concentration calculation. The checks of **audit_reciprocal.py** cover 136 adjacent approximation pairs. [The sign projection note](rigid.md#6-why-the-size-hypothesis-matters) includes small counterexamples to omitting its size hypotheses. These are checks on ingredients. Independent mathematical review of the class-field annihilator, the varying-field estimates and their combination remains important. No priority claim is intended.

**Small failures.** A [second calculation](audit_singletons.py) evaluated the original square-root inequalities at 60 decimal digits and obtained the same 54 pairs. Separately it compared the primitive part from the cyclotomic factor with the result of removing discriminant primes and all earlier primes from $U_n$. It examined $1\le P\le20$, $1\le|Q|\le16$, $13\le n\le600$ with $2t\ge\varphi(m)$ under the sequence hypotheses, using the complex parity restriction for nonreal roots. The two calculations agreed in 32,384 real and 3,546 nonreal cases. The failures in this box were $(P,Q,n)=(1,-4,18),(1,2,18)$. Nothing about the last possible exception follows from this box. Run **python3 audit_singletons.py** with Python 3.11 and SymPy.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, tests, Lean proofs and exposition.
