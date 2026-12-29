# Independent signatures from several short periods

**Proof draft for review.** Let $q$ be an odd prime, $d=(q-1)/2$ and $L=\mathbb Q(\zeta_q)^+$. For positive odd $a$ coprime to $q$ take the signs of the real circular unit
$$
 u_a=\zeta_q^{(1-a)/2}\frac{1-\zeta_q^a}{1-\zeta_q}.
$$
Their binary rank, even after quotienting out the constant vectors, is
$$
 \gg \frac{q^{3/5}}{(\log q)^{2/5}}. \tag{1}
$$
Both congruence classes of $q$ modulo four are allowed here.

**Application.** The [missing-components proof](missing-characters.md) gives the following improvement. Fix coprime nonzero integers $P,Q$ with $\Delta=P^2-4Q<0$ and nontorsion root ratio. Use $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Suppose at least two odd primes divide $n$, write $m=\operatorname{rad}(n)$ and $t=n/m$, and let $q$ be the largest prime of $n$. If $PQ$ is even or $3\mid t$, there is a prime outside $\Delta$ dividing $U$ for the first time at $n$ to odd valuation whenever $q$ is sufficiently large and
$$
 t\ge C(P,Q)\,q^{2/5}(\log q)^{7/5}\,\varphi(m).
$$
This estimate still needs a sizeable repeated part in the index.

## 1. A finite rank bound

The entry in column $1\le j\le d$ is $\lfloor aj/q\rfloor\bmod2$ by the sign of $\sin(\pi aj/q)$. Taking small $a$ gives about $\sqrt q$ independent rows by their distinct first crossings. To get more rows we use small $a$ at several auxiliary moduli simultaneously.

Let $B\ge3$ be an integer and $K$ a set of primes bigger than $B^2$ with
$$
 \sum_{k\in K}k\le L_0=\lfloor(q-1)/B\rfloor .
$$
For each $k\in K$ and each odd $1\le b\le B$, choose $1\le a<2q$ by $ak\equiv b\bmod2q$. Then these $|K|\lceil B/2\rceil$ signature rows are independent modulo constants.

Indeed write $ak=b+2qc$. For the first $L_0\le d$ columns we have
$$
 \left\lfloor\frac{aj}{q}\right\rfloor
 =\left\lfloor\frac{2cj+bj/q}{k}\right\rfloor
 =\left\lfloor\frac{2cj}{k}\right\rfloor
$$
since $0<bj/q<1$. The parity on the right extends to a periodic word of period $k$ on all integer arguments.

![Signature rows at q=167 contain words of periods 11 and 13 on a common initial segment.](signature-periods.svg)

**One period.** At fixed $k$ we have $c\equiv-b/(2q)\bmod k$. A common permutation of the columns in one full period thus gives the words $\lfloor2bj/k\rfloor\bmod2$ for $0\le j<k$. Their first ones occur at $\lceil k/(2b)\rceil$. These positions are distinct since $k/(2b)-k/(2(b+2))=k/(b(b+2))>1$ for $b+2\le B$. This proves independence by triangularity. All entries at zero are zero.

**Several periods.** Suppose the sum of some rows is constant through $L_0$. Group the extended words by period and call each group sum $f_k$. If $|K|=1$ the preceding argument suffices. Otherwise fix $k$ and apply
$$
 \prod_{s\in K,\ s\ne k}(1+T_s),\qquad T_s f(j)=f(j+s)
$$
over $\mathbb F_2$. The constant and every other group disappear. At least $k$ consecutive positions survive the shifts, so the resulting $k$-periodic word is zero everywhere. On $k$-periodic words modulo constants each $1+T_s$ is injective. Indeed if $f(j+s)+f(j)$ is constant, summing through the odd period shows that constant is zero. Since $s$ generates the additive group modulo $k$, $f$ is constant. Hence $f_k$ is constant, so zero by its value at the origin. Independence within each period finishes the proof.

## 2. Optimizing the size

Take $B=\lfloor(q\log q/20)^{1/5}\rfloor$ and use the primes $B^2<k<2B^2$. By the prime number theorem there are $(1+o(1))B^2/(2\log B)$ of them. Their sum is at most $(1+o(1))B^4/\log B$, less than $L_0$ for large $q$. The rank is therefore $\gg B^3/\log B$, proving (1).

For the Lucas application follow [the tensor argument](missing-characters.md#4-a-tensor-estimate-finishes-the-proof). Under failure the number of vectors now satisfies $\log N\gg q^{3/5}/(\log q)^{2/5}$ by (1). Take the tensor power $j=\lfloor c q^{3/5}/(\log q)^{7/5}\rfloor$ for small fixed $c>0$. Then the symmetric tensor dimension $R$ has $\log R\ll_Q j\log q$ and $R\le N/2$. The squared sign surplus is $\gg_Q j/q$, giving
$$
 t/\varphi(m)\ll_{P,Q} q/j\ll_{P,Q} q^{2/5}(\log q)^{7/5}
$$
as claimed.

**Checks.** Run `python3 -B audit_signature_periods.py`. The script checks 281 rows across six finite tests by direct elimination including the constant row. These checks do not establish the asymptotic bound. We have not checked priority for the signature estimate or formalized this draft.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted in the proof, computation and presentation.
