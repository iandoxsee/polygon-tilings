# One asymmetric circular-unit character excludes a missing witness

**Proof draft for review.** See [the return theorem](rank-independence.md) for the extension to all coefficient classes and the distribution conditional on actual first ranks.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex contributed to this argument. We combine the trace calculation in common-failure.md with the two readings in paired-signs.md §4. The test below allows repeated primes in the conductor of the character. It uses a **single** hypothetical Lucas failure and a unit. The cutoff disappears.

Use $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. Take fixed or varying nonzero coprime integers $P,Q$ with nontorsion ratio of characteristic roots, $Q\equiv2\pmod4$. Let $n=N$ or $2N$ for odd $N>12$. Write
$$
 N=Dm,\quad D>1,\quad(m,D)=1,\quad m\text{ squarefree}.
$$
Thus D contains all the repeated prime powers, and may contain any of the other primes. On $G_D=(\mathbb Z/D)^\times/\{\pm1\}$ take a nontrivial character $\chi$ over $\overline{\mathbb F}_2$ of exact conductor D. For an odd positive integer a coprime to D set
$$
 S_a(\chi)=\sum_{1\le x<D/2,\ (x,D)=1} \lfloor ax/D\rfloor \chi(x).
$$
Suppose exactly one of $S_a(\chi),S_a(\chi^{-1})$ vanishes. **Then a missing witness requires the largest prime q of N to lie outside D, and to divide the cyclotomic factor to odd valuation.** In particular $N/q\mid q\pm1$. This leaves no exceptional sign cell, coefficient test or class-number hypothesis. A witness first divides $U_n$ at n outside the discriminant to odd order.

For example $D=1421=49\cdot29$ works with $a=3$ and an order-seven character. Thus the test covers $N=1421m$ with arbitrarily many new primes of arbitrary size, unless the largest lies outside D and the stated return is possible. In particular every $N=1421rs$ with primes $29<r<s<1421r-1$ works at both parities. This is a sufficient condition, not an assertion about how often asymmetric characters exist.

## The two readings

Use $K_f=\mathbb Q(\zeta_f)^+$ and $\eta_{f,j}=\zeta_f^j+\zeta_f^{-j}$ with compatible roots of unity. At a failure put $B=P^2-2Q\mp Q\eta_{N,1}$ in $K_N$ with sign as in common-failure.md. Take J the whole folded Galois group unless an odd valuation occurs, in which case take inertia at q. For $h\in J$, $h(B)/B$ has even odd-place valuations and is $1+2(h\eta_{N,1}+\eta_{N,1})$ modulo four. Indeed off the index a norm prime gives first occurrence, with its parity inherited by a unique degree-one place by the trace presentation. Only q may be old by reduced order, and inertia fixes every place over q. The coefficient hypothesis gives the displayed digit.

Pair this quotient with each conjugate of the real sine unit
$$
 u=\zeta_D^{(1-a)/2}(1-\zeta_D^a)/(1-\zeta_D).
$$
Its signs are the row in the statement. At two divide by a local unit square to write $u$ as $1+2\beta$ modulo four. In the residue ring,
$$
 \beta=\sum_{1\le x<D/2}(\lfloor ax/D\rfloor\bmod2)\eta_{D,ax/2}.
$$
Indeed $\beta^2=(\sigma_2u-u^2)/(2u^2)$ modulo two, with $\sigma_2$ the doubling automorphism. The quotient is $y^a/(1+y^a)+y/(1+y)$ for $y=\zeta_D$ modulo two. Expand $y/(1+y)$ as the sum of even powers $y^2+\cdots+y^{D-1}$ and pair opposite exponents. The bit at $ax$ is the parity difference between x and the positive residue of ax, as in paired-signs.md. Apply inverse Frobenius to obtain the formula. This calculation does not require D squarefree or a basis of traces.

Write $c=m^{-1}\bmod D$. The relative trace of $\eta_{N,1}$ to $K_D$ is $\mu(m)\eta_{D,c}$ by Chinese remaindering and the Ramanujan sum. Thus at the dyadic places the sum of the local Hilbert bits for the undifferenced B against $g u$ is
$$
 T(g)=\operatorname{Tr}_{K_D/\mathbb Q}(\eta_{D,c}\,g\beta)\bmod2,\qquad g\in G_D.
$$
Here we use the unramified dyadic formula in one-unit.md. The quotient by h differences this expression by $g\mapsto g/h$ using the restriction of h. Sum with weights $\chi(g)$. Every nonunit x in the displayed expansion of $\beta$ contributes zero: the translate family factors through a proper divisor of D, on whose kernel $\chi$ is nontrivial. The remaining terms give
$$
 \sum_g\chi(g)T(g)=\chi(2c/a)S_a(\chi^{-1}).
$$
Indeed the trace row $R_D(j)=\operatorname{Tr}(\eta_{D,1}\eta_{D,j})$ evaluates to 1 on every primitive character by common-failure.md §2. In its factorization each local kernel sum vanishes under such a character.

On the real side the same weighted sum is a multiple of $S_a(\chi)$ since the signs of $g u$ are translated by g. Odd finite places give zero for the quotient. Replacing $\chi$ by its inverse if needed, suppose $S_a(\chi)=0$ and $S_a(\chi^{-1})\ne0$. Hilbert reciprocity forces $\chi(h)=1$ for every $h\in J$. This excludes $J=G_N$ by surjectivity and also excludes inertia at any $q\mid D$ by primitivity. The only remaining possibility is the odd return outside D in the statement.

## A small certificate

Let $Z$ be a primitive seventh root in characteristic two. For $D=49\cdot29$ use
$$
 \chi(x)=Z^{\log_3(x\bmod49)+\log_2(x\bmod29)} .
$$
The two bases generate the unit groups and the exponent is taken modulo seven. The character is trivial at minus one and has exact conductor D. The seven counts of negative signs for $a=3$, by increasing exponent, are
$$
                 31,25,29,26,33,32,20.
$$
The polynomial $1+Z+Z^2+Z^4$ is zero modulo $Z^3+Z^2+1$ and one modulo $Z^3+Z+1$. The two factors are reciprocal. Thus exactly one reading vanishes. The companion script verifies this certificate, three more examples, and the undifferenced dyadic trace identity directly. No end-to-end formalization is asserted.

## The exact remaining condition at an old prime

At a remaining failure write $N=qM$, $D\mid M$, $q\equiv\pm1\bmod M$. There is a unique degree-one prime of $K_N$ at which B has odd valuation. Let $\mathfrak p$ be its restriction to $K_D$. For a unit v write $\ell_{\mathfrak p}(v)$ for the bit recording a nonsquare in the residue field. Apply the same weighted calculation to B itself. The real term still vanishes since $S_a(\chi)=0$. At odd places all terms vanish except at that single prime. Thus
$$
 \sum_{g\in G_D}\chi(g)\ell_{\mathfrak p}(gu)
       =\chi(2c/a)S_a(\chi^{-1})\ne0 .                    \tag{*}
$$
Here $c=m^{-1}$ as before, and $\chi(c)=\chi((M/D)^{-1})$ since $\chi(q)=1$. The prime above q on the left is determined by the actual root ratio, not chosen arbitrarily.

There is a coefficient-independent necessary condition even if this label is forgotten. Let $f$ be the degree of the character field over $\mathbb F_2$ and b the order of the character. For each binary linear functional L on that field form a unit $W_L=\prod_g(gu)^{L(\chi(g))}$. All these units are totally positive, by the same vanishing on the real side. They span f dimensions modulo squares: pairing their dyadic digits with the traces $h\eta_{D,1}$ tests L on the orbit of $S_a(\chi^{-1})\chi(2/a)$ under multiplication by $\chi(h)$, spanning the whole field. A square unit has zero digit, so no nonzero L is lost. The Galois action on this space is by the character scalars on the dual field. The extension of $K_D$ obtained by adjoining their square roots therefore has elementary abelian group of size $2^f$ and is Galois over the rationals.

For fixed $D,\chi$, equation (*) requires a single nonzero orbit of size b on this group. Among rational primes splitting in $K_D$ this has relative density $b/2^f$ by Chebotarev, and the same fraction holds in each fixed reduced congruence class forcing splitting. Indeed the commutator with the base Galois group generates the entire elementary abelian kernel (a nonidentity character scalar minus one is invertible). Any abelian subextension over the rationals therefore lies in $K_D$. After adjoining a cyclotomic field containing $K_D$, the relative kernel remains unchanged, and the elements over any permitted rational congruence class fixing $K_D$ have their restriction uniformly distributed among these kernel elements in the Chebotarev counting sense, for conjugation-invariant subsets. At D=1421 this retains seven of eight possible elements. This argument alone does not condition on a Lucas rank. That requires [a separate field intersection](rank-independence.md).

## One label for several characters

The label of the old prime is shared across all tests. Suppose that $\chi_i$ lie in distinct Frobenius orbits, each oriented so that the sign reading vanishes and the inverse reading is nonzero, with possibly different units $u_i$. The spaces of unit classes just constructed are simple binary Galois modules, since the character scalars generate the respective fields. They are pairwise nonisomorphic, since their eigencharacters after extending scalars are the distinct Frobenius orbits of the inverse characters. Consequently their sum is direct, of dimension $d=\sum_i f_i$, and the same commutator argument applies on each summand. The Kummer kernel has size $2^d$.

Changing the label $\mathfrak p$ to $h\mathfrak p$ multiplies every left hand side of (*) by $\chi_i(h)$. In particular the factor $\chi_i(c)$ on each right hand side is absorbed by the **same** change of label. The joint vector of required values thus belongs to a fixed orbit independent of all other factors of N. Its size is the order of the joint image of $G_D$ under the characters, because every required coordinate is nonzero. The fraction retained among splitting primes is this single orbit size divided by $2^d$.

Take $D=2107=49\cdot43$ and $a=3$. Write $z$ for the class of X modulo $X^6+X+1$ over $\mathbb F_2$ and $Z=z^3$, of order 21. Use
$$
 \chi_{t,r}(x)= Z^{t\log_3(x\bmod49)+r\log_3(x\bmod43)} .
$$
The following table gives the inverse readings encoded in binary polynomial coordinates, constant bit first. All direct readings vanish.

| t | r | inverse reading | degree |
|---|---|---|---|
| 1 | 17 | 8 | 6 |
| 3 | 3 | 23 | 3 |
| 5 | 17 | 34 | 6 |
| 9 | 7 | 23 | 6 |

These are primitive because $7\nmid t$ and $21\nmid r$. They give $d=21$ and joint image of size 441. Thus the old-prime test alone retains exactly $441/2^{21}$, about $0.021\%$, of rational primes splitting in $K_D$. The conclusion for any given q failing the test is pointwise for every permitted cofactor and every permitted sequence. The density refers only to this test with the label forgotten. The [independence proof](rank-independence.md) specifies the rank conditions for which the same fraction holds. Run [the certificate check](audit_one_sided_dyadic.py) with standard Python.
