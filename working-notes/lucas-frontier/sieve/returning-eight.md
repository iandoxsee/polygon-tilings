# A returning prime at eight times the odd radical

**Proof draft for independent review.** Let $P,Q$ be nonzero coprime integers with $Q\equiv2\bmod4$ and negative discriminant $\Delta=P^2-4Q$. Let $m=Mq$ be odd squarefree with $M>1$, $q$ its largest prime and $3\nmid m$. Take $n=8m$. Write $C_n=\Phi_n(\alpha,\beta)$ for the homogeneous cyclotomic factor of the Lucas sequence with roots $\alpha,\beta$.

Suppose a witness is missing at $n$ and $q$ occurs to odd order in $C_n$. Put $e=(-1/q)$ in Legendre notation. We prove
$$
                          q\equiv e\pmod3 .
$$
Thus this branch of failure is excluded for $q\equiv-e\bmod3$. The argument uses the upper and lower comparisons at the same cutoff. Their local discrepancy at $q$ simplifies to a real polynomial of degree three. Its sign can be determined without locating the cutoff more precisely than the nearer half.

## 1. The residue calculation

By changing signs take $P>0$, with $\alpha=\sqrt Q\exp(ix)$, $0<x<\pi/2$, and $\beta$ its conjugate. Put $\gamma=\alpha/\beta$, $U_j=(\alpha^j-\beta^j)/(\alpha-\beta)$ and $V_j=\alpha^j+\beta^j$. The ratio has infinite order since its rational trace $P^2/Q-2$ is nonintegral. By [the order argument](mixed-reflection.md#6-the-last-possible-old-prime),
$$
 C_n=e q b^2\equiv1\pmod8,\qquad
 \operatorname{ord}_q(\gamma)=H=8M.
$$
Indeed $C_n\equiv1\bmod8$ fixes the sign and gives $q\equiv e\bmod8$. The order in the residue field implies $q\nmid Q\Delta$.

Whenever $C_n$ is a nonzero square modulo an odd prime $\ell$, reciprocity gives $(\ell/q)=(eq/\ell)=1$. This applies to all odd primes dividing $Q\Delta$, by reducing with one root zero or with the two roots equal and using $\Phi_n(1)=1$. Since $(2/q)=1$, $Q>0$ and $\Delta<0$, we obtain
$$
 (Q/q)=1,\qquad (\Delta/q)=e,\qquad H\mid(q-e)/2 .
$$
For the last assertion use $\gamma=\alpha^2/Q$. In the split case $\alpha^{q-1}=1$ and otherwise $\alpha^{q+1}=Q$ modulo $q$.

Assume now $q\equiv-e\bmod3$ and put
$$
                a=(q+e)/6,\qquad 3a\equiv e\pmod H .
$$
The integer $a$ is odd. **Every prime dividing any of $U_j,V_j$ for $j\mid6a$ is a square modulo $q$.** Indeed these values are odd and prime to $Q$ by the recurrence. At any remaining odd divisor prime $\ell\nmid Q\Delta$ the reduced order divides $2(q+e)$. This integer has 2-adic valuation two, so $\ell\ne q$, and $\Phi_H(\gamma)$ is nonzero there. Even when $\ell\mid H$, a root would have order $H/\ell$ divisible by eight.

Adapt the [quotient test](four-complex.md#2-which-numbers-have-only-square-prime-factors-modulo-q) using $\Phi_H(-X)=\Phi_H(X)$ since $4\mid H$. In the residue field $\gamma^q=\pm\gamma^{-e}$, so
$$
 C_n=\beta^{(q-1)\varphi(H)}
       \frac{\Phi_H(\gamma^q)}{\Phi_H(\gamma)}
    \equiv Q^{(q-1)\varphi(H)/2}\pmod\ell .
$$
Indeed the quotient equals $\gamma^{-\varphi(H)}$ for $e=1$ and one otherwise. The remaining factor $\gamma^{-(q+e)\varphi(H)/2}$ is one since $4\mid\varphi(H)$. This proves the assertion by reciprocity.

## 2. What a sign comparison would require

For odd $u$ use the sine unit $E_u(Z)=Z^{(1-u)/2}(1-Z^u)/(1-Z)$. Take a positive even $l$ such that $3\mid1+8ml$, and put
$$
               r=(1+8ml)/3,\qquad r'=(1+2ml)/3 .
$$
Both multipliers are odd units at their respective conductors. The [upper reference](mixed-reflection.md#2-where-the-prefix-ends) at $r$ gives bit one. Indeed $r^{-1}=3\bmod n$ and only $w=m$ among $w\mid m$ puts $3w/n$ strictly between $1/4$ and $3/4$. At the lower conductor $2m$ the reference bit is zero.

The negative signs are the unit positions $0<j<nx/\pi$ in the first half. For $x<\pi/4$ use the given prefix. For $x>\pi/4$ complement it and reflect $j\mapsto4m-j$, leaving a prefix with $j<2m$. Reflection is multiplication up to sign by $A=4m-1$. Thus in this branch test the conjugates at $\zeta_n^A$ and $\zeta_{2m}^A$ instead. The upper reference bit is unchanged. By the sine cocycle it is the sum of the bits at $Ar,A$, and multiplying an odd argument by $A$ sends its fraction $z$ to $1/2-z\bmod1$. This **toggles** each middle-half bit, with no boundary ties since the numerators are odd. The divisor count is even, so the reference sums are unchanged and the one at $A$ is zero.

Complementing costs zero for each unit. The lower one has even relative degree. For the upper one choose representatives $j=1\bmod4$ of the opposite pairs modulo $8m$. Their sum is zero modulo $m$ by summing over all units twice, and zero modulo eight since $6\varphi(m)$ is divisible by eight. Thus the corresponding roots have product one. Multiplication by $r$ permutes them or their inverses, and there are evenly many. The product of the sine units over the representatives is therefore one, also after conjugation.

On the short prefix the upper and lower floors agree, since
$$
  \left\lfloor\frac{rj}{8m}\right\rfloor
   =\left\lfloor\frac{lj}{3}\right\rfloor
   =\left\lfloor\frac{r'j}{2m}\right\rfloor\qquad(0<j<2m).
$$
By [the finite-place comparison](comparison.md#3-compare-the-finite-and-real-places), the two local sine units at the exceptional place must therefore have **nonsquare ratio**. Here the reduced primitive root at $n$ is $\gamma$ or its inverse, and at $2m$ it is the corresponding fourth power. Reflection replaces $\gamma$ by $-\gamma^{-1}$, since $\gamma^{4m}=-1$.

Write $y=\gamma^{ea}$ and $z=y+y^{-1}$ modulo $q$, so $y^3=\gamma$. Since $3r=1\bmod 2H$ and $3r'=1\bmod 2(H/4)$, the cocycle gives
$$
  E_r(\gamma)=1/E_3(y),\qquad E_{r'}(\gamma^4)=1/E_3(y^4)
$$
and similarly with $-y^{-1}$ in the reflected case. Thus the required nonsquare is
$$
   \begin{cases}
   (z-1)(z^2-3),&x<\pi/4,\\
   -(z+1)(z^2-3),&x>\pi/4 ,
   \end{cases}                                                     \tag{1}
$$
by $E_3(y)=1+z$ and $E_3(y^4)=(z^2-1)(z^2-3)$.

## 3. The real signs force a square

Lift $z$ to the rational number $Z=\gamma^a+\gamma^{-a}=2\cos(2ax)$. The three factors in (1) lift to
$$
 Z-1=\frac{V_{3a}}{Q^a V_a},\qquad
 Z+1=\frac{U_{3a}}{Q^a U_a},\qquad
 Z^2-3=\frac{V_{6a}}{Q^{2a}V_{2a}} .
$$
By §1 all absolute values here have square residues modulo $q$. If $e=1$ even the signs have no effect, giving the contradiction.

Suppose $e=-1$. The Legendre symbol of each of $V_2,V_{6a}$ equals its real sign by §1. But $6a=q-1$ and Frobenius exchanges the roots, so $V_{6a}\equiv V_2/Q\bmod q$. The two signs agree. Thus
$$
       \operatorname{sgn}\big(Z(Z^2-3)\big)
       =\operatorname{sgn}\cos(6ax)
       =\operatorname{sgn}\cos(2x).
$$
If $x<\pi/4$, either $Z>\sqrt3$ or $-\sqrt3<Z<0$, giving $(Z-1)(Z^2-3)>0$. If $x>\pi/4$, either $Z<-\sqrt3$ or $0<Z<\sqrt3$, giving $-(Z+1)(Z^2-3)>0$. Hence in both cases (1) is a square, the required contradiction.

![The direct and reflected comparisons select complementary intervals in a sign chart for the trace.](returning-eight.svg)

The [checks](audit_returning_eight.py) compare the floors and reference bits for eight supports, including $M=35$ with both return signs. For each they compute the local sine units directly on all traces of elements of order $8M$, giving 184 traces altogether. They also sample the real sign chart. These checks concern the identities, not the existence of a failed Lucas sequence. Run with Python 3.10 or later and SymPy, assertions enabled.

~~~sh
python3 -B audit_returning_eight.py
~~~

This proof depends on the linked comparisons. It leaves the returning-prime branch $q\equiv e\bmod3$ open. No end-to-end Lean verification or priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
