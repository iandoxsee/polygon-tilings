---
title: "Which patterns can a dimer count detect?"
subtitle: "Orientation information, spatial response and the role of boundaries"
author: "Ian Doxsee · Research draft for independent review"
geometry: margin=0.87in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. An experiment in the model

On a $k\times L$ rectangle ($k,L\ge2$, area even), every site belongs to one domino. The vertical direction runs across the $k$ rows. Consider two small changes to the energy of a vertical domino. In one experiment all columns change alike. In the other the left and right halves change in opposite directions.

Counting the vertical dominoes retains **all** the information about the first change. For the second change the count has **zero** Fisher information at the symmetric point. Yet the model can be just as sensitive per column to the second change in the long-strip limit. Measuring the difference between the two halves captures that sensitivity.

We give a criterion for an arbitrary edge perturbation, an exact response formula for fields of different wavelengths, and the shifts of uniform susceptibility peaks on rectangles and cylinders. These calculations concern the classical close-packed model and its positive-amplitude quantum realization. They require no number-theoretic conjectures. Our [literature notes](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/response/literature.md) distinguish the classical results, their consequences and possible refinements.

# 2. When does the total count suffice?

Give each edge $e$ positive weight $w_e\exp(t b_e)$, with known $w_e,b_e$ and one unknown real parameter $t$. The probability of a tiling is its product weight divided by the partition function. Write $U(T)=\sum_{e\in T} b_e$ and $V(T)$ for the number of vertical dominoes.

**Information.** The logarithmic derivative of a tiling probability is $u=U-\mathbb E U$. Its mean square is the Fisher information. In the pure state $\psi_t=\sum_T\sqrt{\Pr_t(T)}\,|T\rangle$ with fixed phases, $\partial_t\psi_t=u\psi_t/2$ componentwise and this derivative is orthogonal to $\psi_t$. Thus the pure-state quantum Fisher information also equals $\operatorname{Var}U$ [1–3]. The same state is a ground state of local projectors onto vectors orthogonal to each flippable pair's amplitude vector, as in the [two-orientation example](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/response/quantum.md).

If only a statistic $G$ is recorded, differentiating each probability sum gives the conditional score $\mathbb E[u\mid G]$. The exact loss is
$$
 I_{\rm full}-I_G=\mathbb E[(u-\mathbb E[u\mid G])^2].
$$
In particular there is no loss precisely when $U$ is constant on each fiber of $G$. This is standard [4]. The finite sum calculation, its equality criterion and the common-level implication below are verified in [Information.lean](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/lean/FirstPrimes/Information.lean). Neither the quantum identification nor the rectangle geometry has been formalized there.

**Proposed rectangle criterion.** For each unit face of the grid of sites let $d_f$ be the sum of the two vertical $b_e$ minus the sum of the two horizontal $b_e$. The following are equivalent.

1. The total count $V$ retains all the information at one finite parameter value.
2. All $d_f$ have the same value $d$.
3. There are real site potentials $a_s$ with $b_{st}=a_s+a_t+(d/2)\,[st\text{ vertical}]$.
4. The conditional distribution given $V$ is independent of $t$.

**Proof.** Assume 1. If $L$ is even, fill the two rows of any chosen face vertically throughout and every other row horizontally. Flip the face to horizontal. For every face this realizes a horizontal-to-vertical comparison between the same count levels $L-2$ and $L$. If $L$ is odd, $k$ is even. Fill the chosen two columns horizontally throughout and all other columns vertically. Flipping the face then gives count levels $(L-2)k/2$ and $(L-2)k/2+2$. In either case the increment in $U$ must be the same for every face.

Subtract the vertical field $d/2$. The resulting edge weights in logarithmic coordinates have alternating sum zero around every face. Direct edges from black to white and negate on reversal. Every closed walk has integral zero since the unit face boundaries generate the cycle space. Integrating from a fixed vertex defines a potential. Negating that potential on black vertices gives the required sum form. This is the standard dimer gauge argument [5, §3.2]. Every tiling covers each site once, so $U=\sum_s a_s+(d/2)V$. This implies 4 and then 1. A pure gauge has zero information even before the count is taken.

**A blind measurement.** At a reflection-symmetric background set $U=V_{\rm left}-V_{\rm right}$ for even $L$. Reflection fixes $V$ and negates $U$. Every conditional mean is zero, so $I_V=0$ at $t=0$. Indeed the whole count distribution is unchanged by $t\mapsto-t$. Measuring $U$ retains all the information. At $L=2$ the contrast itself is identically zero. At $L\ge4$ a flip inside the left half gives positive variance. Zero local information does not imply insensitivity to the magnitude of a finite perturbation.

# 3. A product for column-dependent fields

Use vertical weight $x_j$ in column $j$ and horizontal weight $y_j$ across seam $j$ between columns $j,j+1$. Let $V_j,H_j$ denote their respective counts. Put $H_0=H_L=0$. For a free rectangle use the multiset
$$
 \mathcal A_k=\{\cos(\pi i/(k+1)):1\le i\le\lfloor k/2\rfloor\}.
$$
For every $a\in\mathcal A_k$ form $p_0=1,p_1=2a x_1$ and
$$
 p_j=2a x_j p_{j-1}+y_{j-1}^2p_{j-2}.
$$
Then the partition function equals $\prod_a p_L$ multiplied, for odd $k$, by $\prod_{j\text{ odd},\,j<L}y_j$.

To verify this by the Pfaffian method [6], orient each column consistently, reversing direction between columns, and all horizontal edges forward. Each elementary square has an odd number of clockwise edges. Diagonalize the skew path matrix of a single column. Its eigenvalues are $2i\cos(\pi r/(k+1))$ by diagonal similarity to $i$ times the symmetric path matrix. For each positive $a$ the determinant recurrence of its longitudinal block has diagonal $(-1)^{j-1}2iax_j$ and opposite off-diagonal entries $\pm y_j$. Its leading minors are $p_j$ for even $j$ and $ip_j$ for odd $j$. The conjugate block supplies the other factor and the absolute Pfaffian takes the square root. The zero mode for odd width contributes the indicated seam product.

**Interpretation.** Each factor is the sum over ways to fill a path with singletons weighted by $2ax_j$ and pairs weighted by $y_j^2$. Normalizing after inserting count variables gives the joint law of the column and seam counts as a sum of independent path contributions. A singleton contributes one to $V_j$. A pair contributes two to $H_j$. The extra odd-width seam term is deterministic. This independence statement concerns the count representation. The edges of the two-dimensional tiling remain correlated.

**Cylinder variant.** Wrap the $k\ge3$ rows into cycles. For odd $k$ orient the innermost cycle clockwise and alternate as above. For even $k$ reverse one fixed seam edge on every cycle so that the central face also has an odd clockwise count. The cycle spectra are the periodic and antiperiodic Fourier spectra respectively. Taking positive sine values gives the lists
$$
 \begin{array}{ll}
 k\text{ odd}:&\sin(\pi j/k),\quad 1\le j\le(k-1)/2,\\
 k\text{ even}:&\sin((2j+1)\pi/k),\quad 0\le j<k/2.
 \end{array}
$$
For odd $k$ multiplication by 2 permutes the nonzero residues up to sign. The even list keeps multiplicities. The same determinant argument proves the product for these lists.

# 4. Response to a wave

At uniform background $x_j=x>0,\ y_j=1$, let the length tend to infinity first. For a wave number $0\le q\le\pi$ write $S_V(q)$ for the limit of
$$
 \frac1{kL}\mathbb E\left|\sum_{j=1}^L e^{iqj}(V_j-\mathbb E V_j)\right|^2 ,
$$
and define $S_H$ similarly on seams. These are connected structure factors per site. For $0<q<\pi$ either real sine or cosine wave multiplied by $\sqrt2$ gives this same limit for the variance per site. At the endpoints use the constant or alternating sequence of unit magnitude. Thus the formulas give the information density of an additive log-weight field of unit root mean square.

Write $a_0=\cos(q/2),\, b_0=\sin(q/2)$ and $s=ax$ for each mode. Our strip formulas are
$$
 S_H(q)=\frac1k\sum_{a\in\mathcal A_k}
     \frac{s}{\sqrt{1+s^2}(a_0^2+s^2)},\qquad
 S_V(q)=a_0^2 S_H(q).                                           \tag{1}
$$
In particular the total horizontal and vertical counts fluctuate equally at $q=0$.

**Proof.** In a path factor, successive seam indicators $I_j$ are the two-state hard-core chain. The positive transfer eigenvalue is $c=s+\sqrt{1+s^2}$ for the symmetric transfer matrix with rows $(2s,1),(1,0)$. Normalizing by its Perron vector $(c,1)$ gives transition rows $(1-c^{-2},c^{-2}),(1,0)$. Thus $\Pr(I_j=1)=1/(1+c^2)$ and the second eigenvalue is $\rho=-c^{-2}$. For $w=s/\sqrt{1+s^2}$,
$$
 \operatorname{Cov}(2I_j,2I_{j+d})=(1-w^2)\rho^{|d|}.
$$
Finite endpoints have no effect on the limiting density. More explicitly, the finite chain is the stationary chain conditioned to be in state zero at seams 0 and $L$. For fixed separation the average covariance converges to the stationary one. The two-point covariance is bounded by a constant times $|\rho|^{|d|}$ uniformly in the endpoints, since it is the determinant of the normalized two-by-two joint table and that table is a product of bounded diagonal end factors and the $|d|$th transition power. The normalizer is bounded away from zero. Summable domination justifies the Fourier sum and averaging the sine and cosine products.

Summing the geometric series gives $(1-w^2)(1-\rho^2)/(1-2\rho\cos q+\rho^2)$, the summand in (1). Finally $2V_j+H_{j-1}+H_j=k$ holds in every tiling. The squared modulus of the centered Fourier multiplier is $a_0^2$. This proves (1), including the exact zero for vertical alternation already at finite length.

**Returning to the two halves.** For fixed $k$ the contrast of §2 has variance $kL S_V(0)+O(1)$ at uniform background. Its variance differs from that of the sum by four times a cross covariance up to sign. The latter is bounded by a constant times $\sum_{d\ge1} d|\rho|^{d-1}$ per mode. For the sum, the simple leading eigenvalue of each path transfer gives a linear variance with bounded remainder by twice differentiating its log partition function. Thus a measurement losing the entire signal can miss an amount proportional to the area.

# 5. A bulk formula and the best background weight

For fixed $x>0$ and $0\le q<\pi$ take $k\to\infty$ in (1). All three lists give the same integral. Write $S^\infty$ for this iterated limit. With $t=\tan(\arcsin(x\sin\theta/\sqrt{1+x^2}))$ one obtains
$$
 S_H^\infty(q)=\frac1\pi\int_0^{\pi/2}
 \frac{x\cos\theta\,d\theta}{\sqrt{1+x^2\cos^2\theta}(a_0^2+x^2\cos^2\theta)}
 =\frac1\pi\int_0^x\frac{dt}{a_0^2+x^2-b_0^2t^2}.
$$
Hence for $0<q<\pi$,
$$
 S_V^\infty(q)=
 \frac{a_0^2}{\pi b_0\sqrt{a_0^2+x^2}}
 \operatorname{artanh}\left(\frac{b_0 x}{\sqrt{a_0^2+x^2}}\right).
                                                               \tag{2}
$$
At zero the answer is $x/(\pi(1+x^2))$, maximal at 1. At $\pi$ the vertical answer is zero for all $x$.

**Optimal background for a nonconstant wave.** Put $u=b_0x/\sqrt{a_0^2+x^2}$. The unique maximizing $x$ satisfies
$$
 \frac{b_0^2-u^2}{1-u^2}=u\operatorname{artanh}u,\qquad
 x=\frac{a_0u}{\sqrt{b_0^2-u^2}}.
$$
Indeed up to a constant we maximize $\sqrt{b_0^2-u^2}\operatorname{artanh}u$ on $(0,b_0)$. The left side decreases from $b_0^2$ to zero and the right side increases from zero. As $q$ tends to $\pi$ from below, $u$ tends to the unique root $u_*$ of $u_*\operatorname{artanh}u_*=1$. This follows by bracketing on either side of that root. Thus the optimal weight is asymptotic to $a_0u_*/\sqrt{1-u_*^2}$. The best attainable vertical response still tends to zero. These statements concern a known spatial waveform and estimation of its amplitude.

| $q/\pi$ | Optimal $x$ | Peak information per site | At $x=1$ |
|---:|---:|---:|---:|
| 0 | 1.0000 | 0.159155 | 0.159155 |
| 0.5 | 0.7889 | 0.124363 | 0.121013 |
| 0.9 | 0.2277 | 0.032517 | 0.017155 |
| 0.99 | 0.0237 | 0.003313 | 0.000353 |

# 6. Alternation, parity and an energy bound

The vanishing transverse signal and the logarithmically divergent longitudinal signal in the square-lattice model at equal weights are known [7,8]. We quantify the latter along the free strip. Let $n=k+1$, $\delta=1$ for odd $k$ and $1/2$ for even $k$, and $\gamma$ denote Euler's constant. At fixed $x>0$,
$$
 S_H(\pi)=\frac{n}{k\pi x}\left[
 \log\frac{2n}{\pi\sqrt{1+x^2}}+\gamma+2[2\mid k]\log 2\right]
 -\frac{1}{2kx\sqrt{1+x^2}}+O_x(k^{-2}).                       \tag{3}
$$
In particular adjacent even and odd widths have a limiting offset of $2\log 2/(\pi x)$, even minus odd.

To see this, reindex the sum by angles $v=\pi(r+\delta)/n$ for $r=0,\dots,\lfloor k/2\rfloor-1$. In the summand remove the factor $1/x$ and subtract $1/v$ from $1/(\sin v\sqrt{1+x^2\sin^2 v})$. The difference is smooth at zero with value zero. Its integral up to $\pi/2$ is $\log(4/(\pi\sqrt{1+x^2}))$, by substituting $\cot v$. The sum of this smooth remainder equals $n/\pi$ times its integral minus half its value at $\pi/2$, with error $O_x(1/n)$. The singular sum after factoring out $n/\pi$ is $\psi(n/2)-\psi(\delta)$ with $\psi$ the digamma function. Using $\psi(n/2)=\log(n/2)-1/n+O(n^{-2})$ gives (3).

**A variational application.** Take the projector Hamiltonian of §2 normalized so that each nonzero local projector has eigenvalue one. On a rectangle the flip graph is connected [9], so the ratios of amplitudes along all flips fix a unique ground state. Multiply it by the centered alternating seam count $\sum_j(-1)^j H_j$ to get an orthogonal trial vector. Its squared norm is asymptotic to $kL S_H(\pi)$ for fixed $k$. Each flip changes the count by two in absolute value. The energy numerator is therefore $4x^2/(1+x^2)$ times the expected number of horizontally tiled unit faces. The corresponding vertical expectation is $x^2$ times the horizontal one by flipping. The sum of the two expectations is at most $kL/2$ since every flippable square uses two dimers and each dimer belongs to at most two squares. Consequently for the first excitation gap $\Delta_{k,L}$,
$$
 \limsup_{L\to\infty}\Delta_{k,L}
 \le \frac{2x^2}{(1+x^2)^2 S_H(\pi)}.
$$
The upper bound tends to zero as $O_x(1/\log k)$. It is a single-mode estimate in the tradition of [7,8]. It gives neither an asymptotic equality nor the lowest excitation's scaling exponent.

# 7. Boundaries shift the uniform peak

Let $h=\log x$ and maximize the variance of the total vertical count per site as a function of $h$. For a long free strip, the [earlier calculation, §6](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/response/response.pdf) gives a peak at $\pi/(4\sqrt2(k+1))+O(k^{-2})$. We obtain two comparisons.

**Cylinder.** With the length taken to infinity first, the unique peak for sufficiently large circumference is
$$
 h_k=\begin{cases}
 \pi^2/(3k^2)+O(k^{-4}) & k\ {\rm even},\\
 -\pi^2/(6k^2)+O(k^{-4}) & k\ {\rm odd}.
 \end{cases}
$$
Write $f_h(v)=x\sin v/(1+x^2\sin^2 v)^{3/2}$, $g(h)=1/(2\pi\cosh h)$. Equation (1) at zero gives the response per column by summing $f_h$ on the cylinder lists. The even list is a midpoint rule with spacing $2\pi/k$ on $[0,\pi]$. The odd list is half a trapezoidal sum with spacing $\pi/k$. The endpoint derivatives are $x,-x$. Euler–Maclaurin therefore gives $kg(h)+\pi x/(6k)+O(k^{-3})$ and $kg(h)-\pi x/(12k)+O(k^{-3})$ respectively. These estimates hold after two field derivatives on compact intervals. Since $g''(0)=-1/(2\pi)$, setting the first derivative to zero gives the shifts. Global localization follows from uniformly bounded variation of $f_h$ for all real $h$, so the normalized sum tends uniformly to $g$. The second derivative is negative in a neighborhood of zero for sufficiently large $k$.

**Finite free rectangle.** Let both dimensions tend to infinity with $L/k$ in a fixed compact subinterval of $(0,\infty)$ and area even. The unique peak for sufficiently large sizes is
$$
 h_{k,L}=\frac{\pi}{4\sqrt2}\left(\frac1k-\frac1L\right)
     +O(\min(k,L)^{-2}).
$$
In particular the two surface contributions cancel to first order for a square. In that case uniqueness and rotational symmetry give a peak exactly at zero.

For a proof let $N=L+1,n=k+1$, $\alpha_i=\operatorname{arsinh}(x\cos(\pi i/n))$ over the positive free modes. The log partition function from §3 equals
$$
 N\sum_i\alpha_i-\sum_i\log(2\cosh\alpha_i)
     +\sum_i\log(1-(-1)^N e^{-2N\alpha_i}).
$$
The last sum and its first four field derivatives are $O(1)$ on compact field intervals. Indeed $N\alpha_i$ is bounded below by a positive constant times $n/2-i$ and each differentiated $N\alpha_i$ is bounded above in absolute value by a constant times the same distance. Exponential decay dominates every resulting polynomial.

Put $F(h)=x/(1+x^2)^{3/2}$. After two field derivatives, the first sum with its factor $N$ gives $Nng(h)-NF(h)/2+O(1)$ by Euler–Maclaurin. The second term contributes $-nF(-h)/2+O(1)$ since
$$
 \frac1\pi\int_0^{\pi/2}
 \frac{2x^2\cos^2 v}{(1+x^2\cos^2 v)^2}\,dv
 =\frac{x^2}{2(1+x^2)^{3/2}} .
$$
Both estimates permit two further derivatives. Now $F'(0)=-1/(4\sqrt2)$ and $g''(0)=-1/(2\pi)$ yield the stated shift.

For global localization one can instead use the finite product [6]. The variance is the double sum of $4z^2/(1+z^2)^2$ for $z=x\cos(\pi i/n)/\cos(\pi j/N)$ over positive modes. Unpaired terms in $\log Z$ are affine in $h$. The summand is bounded by one and unimodal in each variable separately, giving uniform quadrature error $O(k+L)$ by successive one-dimensional sums. Thus after division by area the convergence to $g$ is uniform. Both finite ends of the weight range have vanishing variance in the limits $h\to\pm\infty$. As for the cylinder, the compact derivative estimates then ensure uniqueness.

# 8. A diffraction interpretation

Place a unit point scatterer at each dimer center. Give sites integer column and row coordinates with spacing one. At wavevector $(q,r)$ denote the horizontal and vertical center sums of $\exp(i(qX+rY))$ by $A_H,A_V$. Summing twice per domino, once at each endpoint, gives the exact finite-board identity
$$
  2\cos(q/2)A_H+2\cos(r/2)A_V=\sum_{\rm sites}\exp(i(qX+rY)).
$$
The right side is independent of the matching. Subtract the means. On either diagonal $r=\pm q$ with $\cos(q/2)\ne0$, the total centered amplitude vanishes identically. This concerns diffuse intensity. The deterministic amplitude may be nonzero.

On the axis $r=0$ the horizontal center sum has a half-column phase relative to the seam count. This does not affect its intensity. In the iterated limit of §5 the connected intensity per lattice site is
$$
 I(q,0)=(1-\cos(q/2))^2 S_H^\infty(q)
       =\frac{x}{64\pi(1+x^2)}q^4+O_x(q^6).
$$
With different constant scattering amplitudes $b_H,b_V$ the prefactor becomes $|b_H-b_V\cos(q/2)|^2$. Thus scattering contrast changes even the small-wave-number behavior. The normalization is per site, half the value per domino. These are statements about a directional limit. No isotropic power law is inferred from an axial slice.

Baake and Höffe [12] already treat the diffraction spectrum of random domino centers, including orientation-dependent scatterers. Gabrielli, Joyce and Torquato [13] explain the fourth-power mechanism and exhibit a related cosine difference for a random subdivision of fixed squares. Here the coefficient follows directly from the weighted, fully packed strip calculation. We have not established priority for this specialization.

# 9. Evidence, limits and references

The programs **boundary.py**, **contrast.py**, **spectrum.py** and **scattering.py** include direct column-mask comparisons and convergence tests. They do not certify the asymptotic analysis. The formulas assume exact packing and spatial weights constant across each column or seam in §§3–7. The general information criterion in §2 permits arbitrary positive background edge weights. Its quantum statement assumes real square-root amplitudes or parameter-independent phases. No conclusion about material performance, preparation noise or experimental quantum advantage is intended.

1. S. Braunstein and C. Caves, [Statistical distance and the geometry of quantum states](https://doi.org/10.1103/PhysRevLett.72.3439).
2. D. Rokhsar and S. Kivelson, [Superconductivity and the quantum hard-core dimer gas](https://doi.org/10.1103/PhysRevLett.61.2376).
3. C. Castelnovo et al., [Generalized Rokhsar–Kivelson Hamiltonians and the stochastic matrix form decomposition](https://arxiv.org/abs/cond-mat/0502068).
4. D. Pollard, [A note on insufficiency and the preservation of Fisher information](https://arxiv.org/abs/1107.3797), Theorem 7.
5. R. Kenyon, [Lectures on dimers](https://arxiv.org/abs/0910.3129).
6. P. W. Kasteleyn, *The statistics of dimers on a lattice I*, Physica 27 (1961), 1209–1225. H. N. V. Temperley and M. E. Fisher, *Dimer problem in statistical mechanics — an exact result*, Philos. Mag. 6 (1961), 1061–1063.
7. R. Moessner and S. L. Sondhi, [Three dimensional resonating valence bond liquids and their excitations](https://arxiv.org/abs/cond-mat/0307592), Appendix and Fig. 2 on the square lattice.
8. R. Moessner and K. Raman, [Quantum dimer models](https://arxiv.org/abs/0809.3051), §1.6.
9. N. C. Saldanha, C. Tomei, M. A. Casarin and D. Romualdo, [Spaces of domino tilings](https://doi.org/10.1007/bf02570703), Discrete Comput. Geom. 14 (1995), 207–233.
10. V. V. Papoyan, [Exact finite-size corrections in the dimer model on a cylinder](https://arxiv.org/abs/2407.19255), §§II, IV. See also [Izmailian, Oganesyan and Hu](https://doi.org/10.1103/PhysRevE.67.066114) and [Izmailian, Papoyan and Ziff](https://doi.org/10.1088/1751-8121/ab2fed).
11. M. E. Fisher and J. Stephenson, [Dimer correlations and monomers](https://doi.org/10.1103/PhysRev.132.1411). N. Wilkins and S. Powell, [Topological sectors, dimer correlations and monomers](https://arxiv.org/abs/2103.03260).
12. M. Baake and M. Höffe, [Diffraction of random tilings](https://arxiv.org/abs/math-ph/9904005), Theorem 4 and (85).
13. A. Gabrielli, M. Joyce and S. Torquato, [Tilings of space and superhomogeneous point processes](https://arxiv.org/abs/0711.3963), especially (29).

This is a draft for review. Established work [7,8,10,11] is central to interpreting the calculations. We make no priority claim. Ian Doxsee used Astra 6.3 extensively on the project. ChatGPT and Codex assisted with the mathematics, literature review, code, formalization and writing.
