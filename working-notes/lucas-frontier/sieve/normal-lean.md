# A Pascal matrix in the Padé table of a rational power

Can high coefficients of a series spoil a rational approximation by making its defining determinant vanish? For a large class of series the first two coefficients settle this question for **all** degrees. Multiplying the rows and columns by suitable rationals reveals consecutive rows of Pascal’s triangle modulo the denominator of the power.

This gives a second proof of the determinant and approximation results of [the square-root argument, §§1–2](normal.md). It also works for nonnegative rational powers. The formal proof starts with an integral power series. It ends with exact orders, degrees, denominator and coefficient bounds, and a nonvanishing statement for adjacent approximations. The height argument in §3 and its applications to Lucas sequences are outside this formalization.

![For the square root of 1 + X the scaled determinant is −45, which is odd. Its residue comes from rows 2, 3 and 4 of Pascal’s triangle.](normal-lean.svg)

## The determinant

Take $F=1+cX+\cdots\in\mathbb Z[[X]]$ and integers $p\ge0$, $q\ge1$. Write $f=F^{p/q}$ for the unique rational formal series with $f_0=1$ and $f^q=F^p$. In degree $n>0$, the equation is linear in $f_n$ with coefficient $q$, so it determines the series successively. Set $f_j=0$ for negative $j$. For $s,k\ge0$ put
$$
T(s,k)=(f_{s+i-j})_{0\le i,j<k},\qquad D_n=q^n n!.
$$
The empty determinant is one. We do not require the fraction $p/q$ to be in lowest terms.

**Congruence.** The following number is an integer with a prescribed residue, even for composite $q$.
$$
 Z=\det T(s,k)\prod_{i=0}^{k-1}\frac{D_{s+i}}{D_i}
 \equiv (pc)^{sk}\pmod q.
$$

**Consequence.** If $r$ is any prime dividing $q$ with $r\nmid pc$, then every block has nonzero determinant and
$$
 v_r(\det T(s,k))=-sk\,v_r(q)-\sum_{i=0}^{k-1}v_r\left(\frac{(s+i)!}{i!}\right).
$$
Indeed $v_r(Z)=0$. For $p=1,q=r=2$ this gives exactly the odd-slope square-root formula. The prime condition matters. With $F=1+X^2$ and $p/q=1/2$, the block $T(1,1)$ vanishes.

### Why scale by a factorial?

With $\theta=X\,d/dX$, differentiation gives $qF\theta f=p(\theta F)f$. Comparing degree $n\ge1$ gives
$$
 qn f_n=\sum_{j=1}^n (pj-q(n-j))F_j f_{n-j}.
$$
The factor $qn$ suggests using $D_n=qnD_{n-1}$. Multiply by $D_{n-1}$ and set $h_n=D_n f_n$. Each $h_{n-j}$ on the right acquires the integer factor
$$
 D_{n-1}/D_{n-j}=q^{j-1}\frac{(n-1)!}{(n-j)!}.
$$
This proves the integrality of $h_n$ inductively from $h_0=1$. Only $j=1$ can survive modulo $q$. Its multiplier $(p-q(n-1))c$ reduces to $pc$, giving $h_n\equiv pc\,h_{n-1}\equiv(pc)^n$.

Multiply row $i$ by $D_{s+i}$ and divide column $j$ by $D_j$. For $j\le s+i$, the new entry is
$$
 \binom{s+i}{j}h_{s+i-j}\equiv\binom{s+i}{j}t^{s+i-j}\pmod q,
 \qquad t=pc.
$$
Entries above this range remain zero. Starting at the bottom, subtract $t$ times the preceding row from each row except the first. Pascal’s identity clears the first column below $t^s$ and leaves the same matrix of size $k-1$ in the lower right corner. Induction gives the determinant $t^{sk}$ without dividing by $t$.

## The approximations

Assume now that a prime $r$ satisfies the condition above. For $a,b\ge0$ take the rows $a+1,\ldots,a+b$ and columns $0,\ldots,b$ of the array $(f_{i-j})$. Let $B_j$ be $(-1)^{b+j}$ times the minor deleting column $j$. Set $B=\sum B_j X^j$ and truncate $Bf$ through degree $a$ to get $A$.

Adjoin row $n$ at the bottom. Expansion along that row gives $[X^n]\,(Bf)$. For $a<n\le a+b$ a row is repeated. For $n=a+b+1$ the determinant is $\det T(a+1,b+1)\ne0$. Hence $A-Bf$ first fails to vanish in degree $a+b+1$. Expanding with row $a$ at the top also gives the first identity below. The last two follow by deleting the indicated columns.
$$
 A_a=(-1)^b\det T(a,b+1),\qquad
 B_0=(-1)^b\det T(a,b),\qquad
 B_b=\det T(a+1,b).
$$
Both degrees are attained and $B(0)\ne0$.

For the pair $(U,V)$ of degrees $(a+1,b+1)$, the cross product $UB-AV$ has degree at most $a+b+1$. Its first nonzero term is in that degree by the two orders of contact and $V(0)\ne0$. Consequently, in any field of characteristic zero, at $x\ne0$ the equations $U(x)=yV(x)$ and $A(x)=yB(x)$ cannot both hold. This works even when a denominator vanishes at $x$.

### A smaller common multiplier

The factorial scaling explains the residue. For height estimates we want a bound exponential in the index. In fact $q^{2n-1} f_n$ is integral for $n\ge1$. Indeed in $[X^n]f^q$ every term besides $qf_n$ uses at least two positive indices summing to $n$. By induction its denominator divides $q^{2n-2}$, and $[X^n]F^p$ is integral.

Put $E=q^2$. For the minor giving $B_j$, the sum of row indices minus the sum of retained column indices is $ab+j$. Thus $E^{ab+j}B_j$ is integral. In $A_i$ each summand $B_j f_{i-j}$ uses just $ab+j+i-j=ab+i$ powers of $E$. Thus a common multiplier for both polynomials is
$$
 E^{ab+\max(a,b)}.
$$
For square roots this improves the sufficient exponent of $4$ from $ab+a+b$ to $ab+\max(a,b)$. We make no optimality claim. Before scaling, if $|f_i|\le H$ through $a+b$, expansion of each determinant and the convolution give
$$
 |B_j|\le b!H^b,\qquad |A_i|\le (b+1)!H^{b+1}.
$$

## Verification

[NormalMain.lean](NormalMain.lean) collects the statements, including the square-root specialization. The formal order statement uses **every** Taylor polynomial of $f$ through degree $N\ge a+b+1$, which retains all coefficients used by the proof.

| Step | Lean files |
|---|---|
| Normalized root, differential recurrence, scaling | [Root](NormalRoot.lean), [Euler](NormalEuler.lean), [Scale](NormalScale.lean) |
| Weighted Pascal matrix, integral determinant, exact valuation | [Pascal](NormalPascal.lean), [Block](NormalBlock.lean), [Valuation](NormalValuation.lean) |
| Signed minors, contact, adjacent pairs, exact degrees | [Pairs](NormalPairs.lean), [earlier determinant lemma](PadeDet.lean), [Degrees](NormalDegrees.lean) |
| Denominators and coefficient bounds | [Denominator](NormalDenominator.lean), [Clear](NormalClear.lean), [Height](NormalHeight.lean) |

From this directory run the [Lean script](verify_normal.sh) with the adjacent Mathlib project available, then the independent [finite audit](audit_normal_rational.py) using Python 3.

```sh
bash verify_normal.sh | diff - normal-lean.txt
python3 -B audit_normal_rational.py | diff - audit_normal_rational.txt
```

The [Lean 4.24.0 log](normal-lean.txt) records 37 axiom inspections, each reporting only `propext`, `Classical.choice` and `Quot.sound`. The version banner may vary by platform. The [finite checks](audit_normal_rational.txt) use direct binomial expansion and exact elimination, including singular examples where the prime condition fails.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the mathematics, formalization and checks. No claim of priority is made.
