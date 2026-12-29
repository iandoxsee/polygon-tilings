# A prime occurring once and the product of the others

**Lemma for the odd radical argument.** In the setting of [the reflection equations](reflected-grids.md#1-reflect-also-at-nonunit-parameters), write $N=ms$ with $m=\operatorname{rad}N$ odd and $s>1$. Suppose $m=hq$, $h>1$, $q$ the largest prime of $m$, $q\nmid s$, $2q>h$ and $q\ge7$. Then neither the end nor the midpoint comparison can hold for every admissible multiplier. There is no absolute bound on $h$ or on the exponents of its prime divisors.

The point is to test **nonunit** parameters. This lemma removes the shift check in [§3](odd-radical.md#3-reflected-slopes-rule-out-both) under the stated conditions. It still requires the prefix restriction and leaves a possible odd valuation over $q$ untreated.

## 1. How translation counts the units

Write $H_d(t)=[2(t\bmod d)>d]$ and use binary coefficients. Put
$$
 F(t)=\sum_{d\mid m} H_d(t),\quad G(t)=F(t)+F(t/2),\quad g(t)=t/(1+st)\bmod m.
$$
Divisions are modular. Take $t=ha$ with $a\bmod q$ nonzero and $1+sha\ne0\bmod q$. The cited comparison gives $F(t)=F(g(t))$ at an end or $G(t)=G(g(t))$ at a midpoint, since $t$ is a nonunit. Now $g(t)=hb$ with $1/b=1/a+sh\bmod q$. Translation by $sh$ is a single cycle and deleting zero leaves a connected path. Thus $F(ha)$ or $G(ha)$ must be constant on $a\ne0$.

There is a short way to read the discrepancy of these bits. Write $C(b)$ for the parity of the number of positive integers through $b$ prime to $h$. It has period $h$ since $\varphi(h)$ is even. Use a nonnegative representative $a$ and put $y=2ha\bmod q$. Then
$$
 f(y):=F(ha)=C(2ha)+C(\lfloor 2ha/q\rfloor)=C(\lfloor 2ha/q\rfloor).
$$
Indeed $F(t)$ counts units modulo $m$ through $2t$ by inclusion-exclusion, and the second count removes multiples of $q$. The first count covers whole periods. The argument of the last count is congruent to $-y/q$ modulo $h$, where $1/q$ is the modular inverse.

For $L=h$ or $2h$, with $0\le y<q$, put $c_L=\lfloor(y+L)/q\rfloor$. Replacing $y$ by $y+L\bmod q$ increases the argument of $C$ by $c_L$ modulo $h$. Therefore
$$
 f(y+L)+f(y)
 =\sum_{i=1}^{c_L}[(iq-y,h)=1]
 =\#\{1\le j\le L:(j,h)=1,\ j\equiv-y\bmod q\}\pmod2.
$$
Here multiplying the new positions by $q$ preserves coprimality to $h$. The substitution $j=iq-y$ then gives the last equality.

Consequently the following two statements hold.

* At an end the counts of units modulo $h$ in each residue class modulo $q$ are even, except possibly in classes $0,h$. Indeed $f(y+h)+f(y)=0$ unless one argument vanishes modulo $q$.
* At a midpoint the counts of units modulo $2h$ in each residue class modulo $q$ are even, except possibly in classes $0,2h$. Indeed $G(ha)=f(y)+f(y/2)$ with modular division by two modulo $q$. Take its difference under $y\mapsto y+2h$. The $L=2h$ count is modified by the $L=h$ count at $y/2$, which removes precisely the even positions after doubling them.

![An odd position in a class of its own modulo 13.](singleton-note.svg)


## 2. Look near the center

For $h\le 2q-3$ at an end consider the position $j=(h-1)/2$, prime to $h$. Another position of that residue would differ by at least $q$, taking it out of $(0,h)$. Nor can $j$ belong to either exceptional class $0,h$ modulo $q$, since both $j$ and $h-j$ are strictly between 0 and $q$. This is a contradiction.

For $G$ take $j=h-2$ unless $h=q\pm2$. In those two cases take $j=h-4$. In all cases $j$ is prime to $2h$. The distances to both endpoints are strictly between 0 and $2q$ and different from $q$. For the adjustment this uses $h\ge5$ and $h+4\le q+6<2q$. Thus $j$ cannot belong to either exceptional class $0,2h$ modulo $q$. Another odd position of its residue would be at least $2q$ away, which is impossible.

## 3. When $h=2q-1$

Here $h$ is composite because $q$ is the largest prime of $m$. Its least prime factor $\ell$ satisfies $3\le\ell\le\sqrt{2q-1}<q-2$.

At an end take $j=(\ell-1)/2$. It is prime to $h$ and strictly between 0 and $q-1$, avoiding the two required residues $0,-1$. The only possible cancellation is at $j+q$. But $2(j+q)\equiv\ell\bmod h$, so that position is absent.

At a midpoint examine the residue $\ell$. In $(0,2h)$ its only odd representatives are $\ell,\ell+2q$. The first is missing. The second is present since $\ell+2q\equiv\ell+1\bmod h$, and every odd prime divisor of the even number $\ell+1$ is smaller than $\ell$. Hence the count at $\ell$ is 1, whereas the only exceptional residues are $0,-2$. This concludes the proof.

The requirement $q\ge7$ avoids a real obstruction to the method. At $h=3$, $q=5$ the units 1 and 5 modulo 6 occupy the two exceptional classes $6,0$ modulo 5. This is only a coincidence of tests.

The [Python check](check_singleton.py) verifies the two translation formulas and nonconstancy for all 2,599 eligible pairs with $q\le200$. This is illustrative only.

The argument is a paper draft, with no Lean verification or claim of priority. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and exposition.
