# An extension to powers of five

**Proposed variant of [the powers-of-three argument](odd.md).** Assume the same conditions on $P,Q,D$. Write $n=5^a u$, $a\ge2$, $u$ odd and coprime to 5. It suffices that $r^4\not\equiv1\bmod 5^a$ for every prime $r\ne5$ in $uD$. Thus one may take any finite set of odd primes away from five and use
$$
 a\ge \max\left(\{2\}\cup\{1+v_5(r^4-1):r\ne5,\ r\in S\ \text{or}\ r\mid D\}\right)
$$
simultaneously for all exponents of primes in that set.

## The new sign calculation

Use $f=5^a$, $s=2\cdot5^{a-1}$ and $g$ indexed by 2 in the notation of the linked note. The order of 2 modulo $5^a$ is $4\cdot5^{a-1}$ by $v_5(16^j-1)=1+v_5(j)$, so $g$ generates the real group. The sign polynomial $X_f$ of $\xi_f$ is coprime to $Z^s-1$. Here are details concerning the repeated factors in characteristic two.

At $f=5$ there is exactly one negative sign so this is immediate. Reduction to the preceding layer works by the same trace norm identity using all five lifts. The only new irreducible polynomial is $\Phi_{5^{a-1}}$, occurring twice. Irreducibility follows from the order of 2. To rule out divisibility even once, reduce $X_f$ modulo $Z^{s/2}-1$. Its coefficients are
$$
 Y(j)=B(j)+B(ij),\qquad B(j)=[f/4<(j\bmod f)<3f/4],
$$
where $i^2=-1\bmod f$ represents the unique involution of the real group and $j$ runs through its cosets. Divisibility by the new factor would make this reduced vector repeat five identical blocks of length $s/10$. Thus $Y(j)$ would be constant over the five lifts $j+t f/5$ of any one unit modulo $f/5$. Indeed the kernel of projection to the lower quotient has order five, and these lifts are all distinct even up to $\{\pm1,\pm i\}$, since those four elements are distinct modulo 5.

On the five positions $t\bmod5$ the support of $B(j+t f/5)$ is two or three cyclically consecutive points, by the half-circle length. The other indicator $B(ij+it f/5)$ has two or three points consecutive in steps of two, since $i\equiv\pm2\bmod5$. For a pair of points the two types are disjoint, and for triples this follows by taking complements. Thus neither equality nor complementarity of the two indicators is possible. This contradicts constancy and proves full sign rank.

## Remaining steps

The regulator calculation in §2 of the linked proof applies word for word with five replacing three. Norm down the tower gives $N(\xi_f)=N(\xi_5)=-1$. All nonprincipal characters have conductor a positive power of five, so reducing to that conductor in the logarithmic sum removes no primes. Thus the conjugates have index the ordinary class number, which is odd by full sign rank.

Apply §3 there with 5 instead of 3. An old prime $r\mid u$ would force $5^a\mid r\pm1$, excluded. The unique prime above 5 permits the lift as before. For §4 use the unique subgroup of order five. Each required decomposition group contains it since at 5 there is total ramification, 2 generates the real group and $r^4\ne1\bmod f$ forces an element of real order divisible by five. The sign test forces invariance under this subgroup. Evaluate at a primitive $5^{a-1}$st root in characteristic two. Every difference coming from $u$ is nonzero there since each index prime has order divisible by five and hence survives the quotient by the involution. The generator difference is nonzero and a constant vector vanishes there. This contradicts invariance just as in the case of three.
