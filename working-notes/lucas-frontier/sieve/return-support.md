# Closing two families of returning primes

**Computer-assisted proof draft.** Suppose $P,Q$ are coprime nonzero integers, $Q\equiv2\bmod4$, and $U_0=0,\ U_1=1,\ U_{j+2}=P U_{j+1}-QU_j$. A witness is a prime outside $P^2-4Q$ which first divides $U$ at the indicated positive index and occurs there to odd order.

Let $R=5$ or $7$ and let $q>R$ be any prime. For **both**
$$
 n=N,\ 2N,\qquad N=R^u q^v,\qquad u,v\ge2 ,
$$
there is a witness. In particular neither exponent nor the larger prime is bounded. For real roots this follows already from [Granville, Theorem 3](https://arxiv.org/abs/1212.6306). For nonreal roots the [squareful argument](squareful.md) leaves exactly the possibility we treat here. The related [digit argument at three](mixed-digits.md) works there without first imposing a return.

![An old prime imposes a congruence whose modulus is tied to the filter in the digit test.](return-support.svg)

## 1. A return fixes the residue

Assume $\Delta=P^2-4Q<0$ and failure. The homogeneous cyclotomic factor satisfies $C_n=\epsilon q z^2$ and $C_n\equiv1\bmod8$ by the squareful argument. Thus $q\equiv\epsilon\bmod8$ with $\epsilon=\pm1$. At every odd prime $l\mid-\Delta$ we have $C_n\equiv(P/2)^{\varphi(n)}\not\equiv0\bmod l$ since the roots coincide and $\Phi_n(1)=1$. This residue is square. Quadratic reciprocity gives $(l/q)=(\epsilon q/l)=1$, so $(\Delta/q)=(-1/q)=\epsilon$. The order of the reduced root ratio divides $q-\epsilon$ by Frobenius and is $n/q^v$ by cyclotomic reduction. Consequently
$$
 q\equiv\epsilon\bmod 8R^2 .
$$
This gives $q\ge199$ and greatly reduces the number of residues in the calculation below.

## 2. The digit test has prescribed value zero

Use [the mixed-digit calculation, §1](mixed-digits.md) with repeated prime $q$, other radical $R$, $D=N/q$, and lifts $r=1+\ell D$ with $\ell=2,4,\ldots,2q-2$. It gives a single pair $0\le b<Rq/2$, $0\le d<q/2$ such that for every lift
$$
 \sum_{\substack{1\le j\le b\\R\nmid j}}\left\lfloor\frac{\ell j+d}q\right\rfloor
 +\sum_{w\in\{1,R\}}[2(w\ell\bmod q)>q]=0\pmod2. \tag{1}
$$

We spell out why the constant there is zero. Since $r\equiv1\bmod 2R^u$, the returning prime contributes zero. In the reference sum the terms at $D,D/R$ vanish and the other two complement the two displayed bits. For a complete block of length $Rq$ and any fixed inner digit $d'$ the sum of $\ell j+d'$ over units is even. The remainders modulo $q$ have even sum too since each nonzero class before the shift occurs $R-1$ times. Dividing the difference by odd $q$ preserves evenness. Translating a block changes the floor by a multiple of $\ell R$, even. Restoring multiples of $q$ adds only even terms. If necessary take the complement of the final block and reflect $j\mapsto Rq-j$, replacing $\ell$ by $2q-\ell$. The floor changes by an even amount and the two reference bits both flip. This proves (1) on the stated half range.

## 3. Finite verification for unbounded $q$

Use the rational tests of [mixed-digits, §§2–3](mixed-digits.md) with its prime variable $p=q$. The filter prime 3 in that calculation is replaced throughout by $R$. Here are the details of the extension.

For a reduced fraction $a/t$ in the verifier use
$$
 c=-aq^{-1}\bmod 2t,\qquad \ell=(a+cq)/t.
$$
This is an even lift of a nonzero residue modulo $q$. Changing it by $2q$ leaves (1) unchanged. For $w=1,R$ the upper-half bit is decided by $cw\bmod t$ with the sign of $a$ breaking ties at 0 and $t/2$, since $2R|a|<q$. Put $x=b/q$, $y=d/q$ and split the rectangle $0\le x<R/2$, $0\le y<1/2$ at the integer heights of $ax+ty$ and $ty$. Write the two floors as $I,J$.

Start each summand from $\lfloor cj/t\rfloor$. Corrections count integer levels between 0 and $(aj+td)/q$ in the class $i\equiv-cj\bmod t$, with upper endpoint included and lower excluded and a minus sign for downward crossings. At level $i$, solve $j\equiv iq/a\bmod t$ and exclude multiples of $R$. The count in $(L,U]$ is
$$
 \sum_{\substack{0\le z<Rt\\ z\equiv iq/a\bmod t\\ R\nmid z}}
 \left(\left\lfloor\frac{U-z}{Rt}\right\rfloor
 -\left\lfloor\frac{L-z}{Rt}\right\rfloor\right).
$$
The limits use $0,b$ and either $\lfloor(iq-td-1)/a\rfloor$ for $a>0$ or $\lfloor(td-iq)/(-a)\rfloor$ for $a<0$. Which endpoint applies is determined by $I,J$ exactly as in the linked calculation. Hence the moduli $2R|a|t,4Rt,2R|a|$ suffice for $q,b,d$, respectively. They preserve the class and shift each endpoint by a multiple of $2Rt$. The baseline sum has period $4Rt$ by pairing consecutive blocks of length $2Rt$.

At each stage take least common multiples with the preceding moduli. For the current modulus $L$ of $q$ retain only units congruent to $1$ or $-1$ modulo $\gcd(L,8R^2)$. This filter uses §1. The rational polygon splits keep the closure of every piece of positive area. A simultaneous small increase of $y$ preserves all exact floors, even at ties, and a still smaller change of $x$ can move a point off the left edge. Thus every possible solution is represented.

Run [the verifier](audit_return_support.py) with Python 3.10 or later, assertions enabled.

~~~sh
python3 -B audit_return_support.py 5
python3 -B audit_return_support.py 7
~~~

For $R=5$ the last test $1/6$ removes 240 states. For $R=7$ the last test $1/12$ removes 112. Thus (1) is impossible in both cases. Each run also checks 3,280 sample evaluations against the original floors. These samples validate conventions. The exhaustive rational polygon calculation is the finite part of the proof.

This argument requires both primes to repeat. A larger filter $R$ or additional prime factors would require separate verification. The argument has no end-to-end Lean verification or claim of priority. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
