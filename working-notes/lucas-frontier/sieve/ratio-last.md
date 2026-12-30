# The last five square-ratio certificates below 3000

**Computational corollary of the [simultaneous annihilator](annihilator.md).** Suppose $17\le p<3000$ is prime and the Lucas parameters meet the hypotheses of that note, including $Q\not\equiv2\bmod4$. At either $p$ or $2p$, absence of a first divisor outside the discriminant of odd valuation implies that every adjusted ratio $V_i/V_1$ is square in $\mathbb Q(\zeta_p)^+$. The coefficient sizes are unrestricted. Both real and nonreal roots are included.

**Witness consequence.** If $4\parallel Q$, this gives an actual witness at both $p$ and $2p$ for every prime in the range. Here $c=0$ and $v_2(1/z)=2$ because $P$ is odd and $P^2-2Q$ is odd. Thus the square ratios contradict the [shallow-center obstruction](shallow.md). Both signs of the discriminant are allowed.

Only the conductor range is finite. The finite computations certify implications in the proof that hold for all allowed $P,Q$. They do not prove existence of such a divisor at every index above 30.

![The 424 conductors split by the degree of the class-group computation needed.](ratio-last.svg)

## Why five more fields suffice

The earlier check leaves five conductors. Use $h$ for the period of the simultaneous test and $m$ for its odd part. The smaller field $E$ in the proof is the unique degree-$m$ subfield of $\mathbb Q(\zeta_p)$, automatically totally real since $m$ is odd. The earlier proof needs two checks.

* At the auxiliary prime $\ell$, the character signs on the indicated subgroup must rule out every reduction of the coefficient except the special values of [property 1](annihilator.md#1-the-claim). The script tries every element of the projective line over the prime field, including infinity, for each of $c=0,1,-1$.
* The ideals above $\ell$ must generate $\operatorname{Cl}(E)/2$. We give a quick certificate, followed by a slower cross-check computing the full class group.

| $p$ | $h$ | $m$ | $\ell$ | $r=\operatorname{ord}_m(2)$ | $2$-primary class group |
|---:|---:|---:|---:|---:|:---|
| 491 | 7 | 7 | 983 | 3 | $(\mathbb Z/2)^3$ |
| 827 | 7 | 7 | 8269 | 3 | $(\mathbb Z/2)^3$ |
| 941 | 10 | 5 | 5647 | 4 | $(\mathbb Z/2)^4$ |
| 2161 | 5 | 5 | 12967 | 4 | $(\mathbb Z/2)^4$ |
| 2927 | 7 | 7 | 23417 | 3 | $(\mathbb Z/2)^3$ |

For example, at $p=827$ the smaller prime 3307 also splits completely but all seven primes over it are principal. Their columns have rank zero. The choice 8269 matters because splitting alone says nothing about generation.

## A certificate using one prime ideal

The idea is to exhibit one nonprincipal ideal whose square is principal and show by a unit index that its conjugates account for the entire 2-part. All computations in this section are exact. The number field routines propose units, a generator and exponent vectors. The verifier checks each one separately.

Write $U=\mathcal O_E^\times$, $\Gamma=\operatorname{Gal}(E/\mathbb Q)$ and
$$
 \pi=N_{\mathbb Q(\zeta_p)/E}(1-\zeta_p),\qquad
 D=\langle -1,\sigma(\pi)/\pi:\sigma\in\Gamma\rangle.
$$
The ratios are units because $\pi$ generates the unique prime above $p$. With $h_E$ the ordinary class number, the index is
$$
                       [U:D]=2^{m-1} h_E. \tag{1}
$$

Here is the normalization. Write $\lambda_\sigma=\log|\sigma\pi|$. In the logarithmic regulator determinant for these ratios, delete the identity row and use the nonidentity columns. Its entries are $\lambda_{\tau\sigma}-\lambda_\tau$. This is the matrix on the coordinate-sum-zero space of $(\lambda_{\tau\sigma})_{\tau,\sigma}$ in the basis $e_\sigma-e_1$. Reversing the column indices changes only the determinant sign on this space. The absolute determinant therefore equals
$$
 \prod_{\chi\ne1}\left|\sum_{\sigma\in\Gamma}\chi(\sigma)\lambda_\sigma\right|
 =p^{(m-1)/2}\prod_{\chi\ne1}|L(1,\bar\chi)|.
$$
Indeed the sum unfolds into $\sum_{a=1}^{p-1}\chi(a)\log|1-\zeta_p^a|$. For each nontrivial character, even and primitive modulo $p$, expand the logarithm with radius below one and take the limit to obtain $-\tau(\chi)L(1,\bar\chi)$ with Gauss sum of magnitude $\sqrt p$. The Dedekind zeta factorization for the abelian field gives the product of $L$-values as the residue at one, since the trivial factor is the Riemann zeta function. The discriminant is $p^{m-1}$ by total tame ramification. The analytic class number formula for a totally real field with two roots of unity thus gives absolute determinant $2^{m-1}h_E R_E$. Dividing by the regulator $R_E$ proves (1).

For the selected prime $\mathfrak l\mid\ell$, the verifier checks the following data.

1. There are $m-1$ units $u_i$ and an element $\alpha$ with $(\alpha)=\mathfrak l^2$. The $m+1$ elements $u_i,-1,\alpha$ are independent modulo squares, certified by a binary matrix of quadratic residue bits at odd split primes away from $p\ell$. At $p=2927$, for example, the primes above 3 give rank seven and adding those above 7 gives rank eight.
2. Each nonidentity ratio $\sigma(\pi)/\pi$ is a signed product of the $u_i$. The absolute determinant of the exponent matrix equals $2^{m-1+r}$.

The first check implies $U'=\langle -1,u_i\rangle$ has odd index in $U$ by Dirichlet's unit theorem, since the units already span $U/U^2$. The second gives $[U':D]=2^{m-1+r}$. Thus (1) gives $v_2(h_E)=r$. This argument determines only the 2-part. Also $\mathfrak l$ cannot be principal. Otherwise $\alpha$ would be a unit times a square, violating independence.

The conjugates of $[\mathfrak l]$ span a nonzero binary space killed by $1+\sigma+\cdots+\sigma^{m-1}$ for a generator $\sigma$ of $\Gamma$, since the product ideal is $(\ell)$. For prime $m$ every irreducible factor of this polynomial modulo two has degree $r$, by Frobenius on the primitive $m$th roots. Thus the span has dimension at least $r$. By the class-number valuation it is the entire 2-primary subgroup, proving generation modulo two.

The script obtains $\pi$ directly in the period basis of $E$. For cosets $C$ of the $m$th powers modulo $p$ use $\theta_C=\sum_{a\in C}\zeta_p^a$. As in the [cubic verification](annihilator.md#4-checking-the-certificates) the periods are an integral basis and counting gives their multiplication table. Multiply the factors $1-X^a$ for $a$ in the identity coset modulo $X^p-1$. The nonconstant coefficients are constant on each coset. Subtract the constant coefficient from each using $\sum_C\theta_C=-1$, then change to the power basis of the first period by exact rational arithmetic.

## Reproduction

Run the earlier [Python certificate](audit_annihilator.py) and the [five-field verifier](audit_ratio_last.py) from the same directory.

```sh
python3 audit_annihilator.py
python3 audit_ratio_last.py
```

The second script requires PARI/GP on the path as `gp` or named in the environment variable `GP`. The checks use PARI/GP 2.17.2. See the [PARI number-field functions manual](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html).

For a separate class-group check run `python3 audit_ratio_gp.py` using [this script](audit_ratio_gp.py). It calls `bnfcertify` without a flag to certify the full class data unconditionally and checks that the classes of all primes above $\ell$ have binary rank $r$. The two class-group methods share the software library and the same residue tests. The direct certification at conductor 2927 can take several minutes.

The counts are 398 full row ideals, 21 cubic certificates, two quintic certificates and three degree-seven certificates. The mathematical argument remains a proof draft for independent review. The certificates rely on the software calculations and have not been checked in Lean.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, exposition and verification.
