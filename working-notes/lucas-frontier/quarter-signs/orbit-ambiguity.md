# Halving with unknown signs and moving index primes

[Earlier rank test](composite-orbit.md) · [Local half equations](closed-orbit.md) · [Certificate](audit-ambiguity.py) · [Output](audit-ambiguity.txt) · [Lean implications](OrbitAmbiguity.lean)

**Paper result for review.** The projected unit digit matrix need not have full rank. This note gives a replacement in three parts.

* Certify absence of **ordinary** class group obstructions by a unit norm test through a quadratic tower.
* Permit unknown real signs and, when necessary, unknown valuation bits at the odd index primes. Use reciprocity to constrain them.
* Recover zero classes only in the zero-digit fiber of the *paired* Kummer problem. On other fibers use a quotient as the global obstruction. No choice of a map from each digit to one signature is needed.

The example at $N=201$ has an actual rank defect and the orbit subgroup permutes the three primes over 3. The calculation excludes all coefficient rows, subject to the same geometric and local arguments as [the two-orbit descent](orbit-descent.md). There is no bound on the coefficients. This is a sufficient criterion, with no assertion of success for every support.

## 1. The ordinary class group through a quadratic tower

For an odd group $J$ of field automorphisms write $E_J=1-|J|^{-1}\sum_{a\in J}a$ on 2-primary modules, and $e_J$ for its binary reduction. Write $C_L$ for the 2-primary **ordinary** class group and $U_L$ for the units. All fields here are totally real, abelian over $\mathbb Q$, and unramified above two.

**Quadratic step.** Let $L/F$ be quadratic, $\tau$ its involution and $J$ an odd subgroup acting on $L$. Its restriction to $F$ is faithful. Suppose $E_J C_F=0$. Let $T$ be the finite primes of $F$ ramifying in $L$. Form the matrix of the quadratic characters of any list of units of $F$ in the residue fields at $T$, one bit at each prime. If its $e_J$-projected columns have rank
$$
                  |T|-\#(T/J),                                            \tag{1}
$$
then $E_J C_L=0$.

Proof. Put $L_0=L^J$, $F_0=F^J$. The finite ramification count for $L_0/F_0$ is $t_0=\#(T/J)$ because the vertical extensions have odd degree and inertia orders multiply in towers. Write $t=|T|$ and
$$
   W=U_F/(U_F\cap N_{L/F} L^\times),\qquad
   W_0=U_{F_0}/(U_{F_0}\cap N_{L_0/F_0} L_0^\times).
$$
These are binary. Restriction embeds $W_0$ in $W^J$ since norms upstairs norm down to norms downstairs, raising an element of $F_0$ to the odd power $|J|$. A unit that is a field norm has square residue at a ramified prime, since the prime is odd, the norm source must be a unit there and the relative involution acts trivially on the residue. Thus the matrix factors through $W$ and (1) gives $\dim W-\dim W_0\ge t-t_0$.

Chevalley's ambiguous class number formula for the two quadratic extensions gives
$$
 \log_2|C_L^\tau|-\log_2|C_{L_0}^\tau|
  =\log_2|C_F|-\log_2|C_{F_0}|+t-t_0-\dim W+\dim W_0.
$$
Here ordinary classes and field norms of elements are essential. There is no infinite-place contribution. Extension and norm identify the groups downstairs with the $J$-invariants on the 2-primary parts. This follows by composing the maps in both orders. The first difference on the right is zero and the left side is nonnegative. Hence $(E_J C_L)^\tau=0$. A nonzero finite abelian 2-group would give a nonzero binary 2-torsion space, and an involution on it has nonzero invariants. This proves the step.

The argument iterates, for example from the maximal odd-degree subfield to a real cyclotomic field through any tower of quadratic steps. The starting ordinary group still needs a certificate. At each step a ramified prime moved by $J$ contributes to a **rank target**, with no requirement that $J$ fix that prime. This is useful precisely where the full digit test of [Composite orbits §1](composite-orbit.md#1-a-rank-criterion-with-an-exact-converse) cannot hold.

### Uniform test on $N=3q$

Let $q>5$ be prime, $F=\mathbb Q(\zeta_q)^+$ and $L=\mathbb Q(\zeta_{3q})^+$. The real group upstairs is cyclic of order $q-1$ since one can choose the sign to be 1 modulo 3. Let $J$ be its maximal odd subgroup. The quadratic step ramifies at the prime above $q$ and
$$
            s=(q-1)/(2\operatorname{ord}_{\pm q}(3))
$$
primes above 3, with order taken up to sign. Write $s=2^a b$ with $b$ odd. If $E_J C_F=0$, the following polynomial test suffices for $E_J C_L=0$. For each selected unit form $v_i(X)$ from its $s$ quadratic residue bits at 3, ordering the primes by a generator. Require
$$
       \gcd\left(v_1,\ldots,v_n,\frac{X^s-1}{X^{2^a}-1}\right)=1
                        \quad\text{over }\mathbb F_2.
$$
Indeed all translates of each unit may be used. The $J$-orbit size on the primes over 3 is $b$. In the cyclic shift ring of length $s$ the first factor $X^{2^a}-1$ gives the invariant part and the coprime complementary factor gives the projected part. Thus the displayed gcd is exactly the condition for generating the latter. If $s$ is an odd prime and 2 generates its multiplicative group, a single nonconstant vector suffices by irreducibility of $\Phi_s$.

For **any** choice of two orbits in $J$ the roots are distinct on reduction at 3 because $J$ maps injectively into the real group modulo $q$ and $q>5$. The only possible starting correction is over $q$, which has just one prime upstairs. Consequently there are no extra valuation variables in this whole family, regardless of how small the decomposition group at 3 is. The sign, pairing and local tests below still have to succeed.

## 2. Reciprocity with extra variables

Use odd squarefree conductor $N$, $K=\mathbb Q(\zeta_N)^+$, $G=\operatorname{Gal}(K/\mathbb Q)$, $B=\mathcal O_K/2$. Assume $E_J C_K=0$. The same holds on any $e_H$ component for $H\le J$. Let $A=H$ or $J$. Take an $e_A$-projected square class $x$ of $K$ with even valuations except possibly at a stable set $\mathcal P$ of odd primes. Write $s(x)$ for its negative-sign vector, $v(x)$ for valuation parities on $\mathcal P$, and $L(x)$ for its digit at two, as in [the original test](orbit-descent.md#2-retain-just-the-necessary-square-classes). All three vectors are projected. At two remove even powers of the uniformizer before computing the digit.

For any collection of test units $u$ set
$$
  R(s,v)_u=s\cdot s(u)+\sum_{\mathfrak p\in\mathcal P}
                    v_{\mathfrak p}\,[u\text{ nonsquare mod }\mathfrak p],
 \qquad
  D(l)_u=\operatorname{Tr}_{B/\mathbb F_2}(lL(u)).
$$
Then
$$
                   R(s(x),v(x))=D(L(x)).                                \tag{2}
$$
This is quadratic Hilbert reciprocity. At odd places the pairing with a unit gives the indicated valuation bit times the residue character. At two a unit modulo squares is $1+2a$ and $L(1+2a)=\bar a^2$. The [unramified dyadic formula](trace-screen.md#the-trace-identity) applies since absolute trace is unchanged by squaring. Signs give the archimedean pairing.

**Detection.** If $s(x)=v(x)=L(x)=0$ then $x=0$ as a square class. Indeed $L=0$ means square modulo four, by applying the inverse Frobenius to its defining congruence. Together with even finite valuations this gives an extension unramified at every finite prime. Zero signs imply splitting at every real prime. The corresponding character belongs to the dual of the ordinary binary class group. Class field theory respects the $J$-action and the averaging projector is self-dual under inversion. The projected character must therefore vanish. No hypothesis on the full narrow group or full signatures is used.

## 3. Starting at the Lucas point

Use the notation of [Composite orbits §4](composite-orbit.md#4-extension-of-the-all-height-test), $1<H<J$, $k\in J\setminus H$, two orbits $I=H\cup kH$ and the original admissibility assumptions. No containment of $J$ in a decomposition group is imposed. Put $A=J$ in (2). Take the allowed valuations $v$ to be in the projected space on the primes above the largest prime factor of $N$. At failure all other finite valuations of $B_1$ are even, by [the reduction at index primes](composite-lift.md#2-why-the-correction-disappears). Write $s_t$ for each prefix of $G$ ordered by increasing least absolute representative, including the empty and full prefixes. Its complement gives the same projection.

* When $Q\equiv2\bmod4$, require that $R(e_J s_t,v)=D(e_J\eta_1^2)$ have no solution over these choices. Indeed $L(B_1)=\eta_1^2$ and the real signs are a prefix or its complement.
* Otherwise take the usual $\lambda_1$, equal to 1 for even $PQ$ or $1+c'\eta_1$ for odd $PQ$, $c'=\pm1$ congruent to $sQ\bmod4$. Put $s_\lambda=s(\lambda_1)$. Require that
$$
              R(e_J(s_t+s_\lambda),v)=0
                     \quad\Longrightarrow\quad
              e_J(s_t+s_\lambda)=0,\quad v=0.                         \tag{3}
$$
Indeed $x=e_J[B_1/\lambda_1]$ has zero digit by the same congruences as in the linked proof. The ideals of $1\pm\eta_1$ are conjugation-invariant under $G$ by the cyclotomic factorization into quotients of $1-\zeta^a$, so contribute no projected valuation. By detection, (3) implies $x=0$. Thus the starting ratios are square for any two indices in $J$ and we have the required rational point on the two-orbit curve over $M=K^H$.

Even with unrestricted valuations, each fixed prefix gives a linear system. If the primes in question are all fixed by $J$, the valuation space is zero.

## 4. Global halves from the paired test

Now take $A=H$ and allow $\mathcal P$ over every prime dividing $N$. Away from $N$ the denominator and difference conditions for the transformed roots give even valuations of all Kummer ratios as in the [base argument](orbit-descent.md#3-from-local-divisibility-at-two-to-a-global-half). One may omit any index prime where the transformed roots have mutually equidistant differences at every place. In fact translate by one root and scale by a common difference, scaling $y$ by the corresponding $h$th power. This makes the roots integral and pairwise distinct on reduction. A point then has all factor valuations equal or at most one positive and even. Norms preserve the parity assertion on their ratios. One may also omit primes fixed by $H$ by projection. For all other index primes keeping the entire projected valuation space is safe.

For a global point on the Jacobian, apply $e_H$ to the square classes of the two Kummer representatives, obtaining $x_1,x_k$. These are products of ratios because $h$ is odd. Differences of their translates recover the original ratios by the two-orbit cancellation. For $i=1,k$ let $l_i=L(x_i)$. Let $P(s_1,s_k)$ be the linear map to all the mismatches of real signs on adjacent sorted pairs, expanding the two vectors by $H$-equivariance. A global point has $P=0$. On the two copies of allowed projected sign and valuation spaces form
$$
    T(s_1,v_1,s_k,v_k)
          =(R(s_1,v_1),R(s_k,v_k),P(s_1,s_k)).
$$
**Paired test.** Require $T$ injective. On local projected digit pairs use as obstruction
$$
    \Omega(l_1,l_k)=(D(l_1),D(l_k),0)\bmod\operatorname{im} T.             \tag{4}
$$
Every global point gives zero in (4) by (2). If a global point has zero projected digits then injectivity gives zero signs and valuations of both classes. Detection in §2 makes both trivial. All ratios are consequently square, giving a global half by the Kummer criterion over the splitting field and descent by the odd norm. This proves the two exact inputs needed by [the closed local calculation](closed-orbit.md). In particular replace its mismatch output by (4) in the branch, torsion, shallow and final tests. Every image and intersection test, including those on masks shared between several curves, still uses binary linear algebra. Use the paired test for each curve on which actual global halving is needed.

The quotient in (4) matters. Computing a residual for one arbitrarily chosen signature is insufficient. One may eliminate sign and valuation columns once, then use a fixed *linear* reduction modulo their span on every digit pair. Full row reduction, or eliminating every pivot in order even after encountering a free coordinate, supplies such a reduction.

### Further relaxation for ordinary classes visible at two

There is also a variant when $E_J C_K$ is nonzero. Suppose its binary quotient is generated by the projections of primes over two. Then the detection statement in §2 remains true **provided the class is square at every dyadic place**. Indeed its ordinary class character is then trivial on the indicated generators. One way to certify this generation in a quadratic step is to use the ordinary class group of the ring with 2 inverted, with a corresponding ambiguous-class formula. Alternatively use ideal relations among ordinary class generators.

Here are the precise changes without assuming local squareness follows from a zero digit. In the starting step with $Q\not\equiv2\bmod4$, the projected class is $e_J[1-ta_1]$ since the factors differ by common classes. It is dyadically square for $m\ge3$. At $m=2$ its local unramified character bits are the componentwise absolute traces of $e_J a_1$, by reducing $1-ta_1$ modulo eight. If these are zero the same conclusion holds. If nonzero they must be values on the dyadic primes of an ordinary projected character. A vector outside this image excludes failure, and a nonzero vector inside it leaves the initial step unresolved.

For subsequent division, assume the local half equations are **soluble** at each place for the given formal point or formal point plus $D$, with $D$ the infinity difference. Then the global Kummer ratios are locally square, so the paired test once again gives global halving. This covers the deep iteration down to depth one because $\mathcal F_2=2\mathcal F_1$ and $D$ has a global half from the odd first orbit of branch points. It also covers the shallow input once the starting ratios are square, since the Lucas point has Kummer ratios $(1-ta_i)/(1-ta_j)$. At the final depth, if the local equations for leading vector $e$ are insoluble one cannot claim a contradiction merely from insolubility in this variant. The same zero-sign and zero-valuation conclusion still holds. The local character vectors of the two projected representatives must therefore come from ordinary projected characters. Their values are the absolute traces of $e_H((1+S)a_i)$ for $i=1,k$ by the local representatives in [the split argument, §3](split-orbit.md#3-deep-iteration-and-the-last-trace). A vector outside the character image excludes the case. Otherwise that case remains unresolved. Use this relaxation with the first final test only unless local solubility or the character check has also been established at later tests. The example below uses the stronger ordinary-group hypothesis.

## 5. Audited case outside the old decomposition condition

Use $K=\mathbb Q(\zeta_{201})^+$ and $F=\mathbb Q(\zeta_{67})^+$. Then $[K:F]=2$ and $G$ is cyclic of order 66 by projection after fixing the sign of the residue modulo 3. Take $J=\langle2\rangle$ of order 33 in $G$, $H$ of order 3 and $k=2$. The decomposition group at 3 has order 22 since 3 has order 11 up to sign modulo 67, so **$H$ moves the primes over 3**. The seed ranks in [the earlier test](composite-orbit.md) are 62 of 64 for $J$, and 42 of 44 for $H$.

The prime-conductor signature test at 67 gives 33 independent signatures, hence odd ordinary class number by [the prime index argument](individual-collapse.md#2-arithmetic-input). The quadratic extension ramifies at the single prime above 67 and three primes over 3 by the cyclotomic inertia groups. The latter are one $J$-orbit, giving target 2 in (1). The unit
$$
             \sum_{j=-3}^3 \zeta_{67}^j
$$
already has a nonconstant quadratic character vector at those three primes. In detail, in the residue algebra modulo three multiply its translates by $3^i$ for $0\le i<11$. The product $w$ has entries $\pm1$ giving the local quadratic characters, since $(3^{11}-1)/2=1+3+\cdots+3^{10}$. The check $w^2=1$ passes and the product of its translates by all nonidentity elements of $J$ differs from 1. The projected character is therefore nonzero. Its translates span the two-dimensional augmentation representation on three letters since the three-cycle permutes all nonzero even-weight words. The quadratic step now gives $E_J C_K=0$.

No valuation variables are needed here. The prime above 67 is fixed, and at 3 the exponents of the six roots are all distinct up to sign modulo 67. Indeed the odd group $J$ maps injectively to the real group modulo 67. The reduced traces are distinct and the denominators for the finite centers are units since the reduced roots have order 67.

For $f=201,67$, use the units
$$
             u_a=\zeta_f^{(1-a)/2}(1-\zeta_f^a)/(1-\zeta_f),
 \qquad 1\le a<f,\quad (a,f)=1,\quad a\text{ odd}.
$$
At embedding $i$ use sign $\lfloor ai/f\rfloor-\lfloor i/f\rfloor\bmod2$ and digit $r_a+r_1$ with $r_a=\zeta_f^a/(1-\zeta_f^a)$. The denominator sign at the smaller conductor is important. For a real residue $x$ compute the real-field trace by the full cyclotomic trace of $xr_1$ using conductor 201, since $r_1+\bar r_1=1$ in characteristic two. The trace of each power of $\zeta_{201}$ is the Ramanujan sum, odd exactly for unit exponents. The script checks (2) between all test units as a consistency check.

The projected sign span at $H$ has rank 42 in dimension 44, so the supplied unit signatures alone leave two unknown bits per orbit. The paired map nevertheless has rank 88 out of 88 at all five centers. All 67 prefix choices are checked in each starting row. For the closed local tests $r=b=2$, so the torsion and branch targets are 0 and 1. Every first deep test and every applicable shallow test gives a nonzero class in the required quotient. The printed weights are for particular representatives. The checks test membership in the full relevant image.

Consequently the paper argument gives witnesses for all admissible coefficients at $201$ and $402$, and hence all $2^a3^b67^c$, $a\ge0$ and $b,c\ge1$, by [shared support](PowerDescent.lean).

Run `python3 -B audit-ambiguity.py` with SymPy and assertions enabled. It reuses the cyclotomic and local formulas of [the closed calculation](closed-orbit.py), so is not an independent audit of those formulas. [OrbitAmbiguity.lean](OrbitAmbiguity.lean) proves the order comparison given the two Chevalley formulas and rank bounds, the involution argument, and the linear implication behind (4). The class number and reciprocity arguments, geometric descent and numerical certificates are external to Lean. The main unresolved requirements are an ordinary class certificate, enough paired comparisons, and a nonvanishing local test at each support.
