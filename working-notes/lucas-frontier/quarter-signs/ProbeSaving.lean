import OAI.NumberTheory.ABC.Rational.ProbesDivisor
import OAI.NumberTheory.ABC.Residual.HassePower
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.ABC.Probes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace LucasTail.Probe
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField MvPolynomial
open scoped NNReal
variable {K : Type} [Field K] [NumberField K] {σ : Type}

/- The polynomial inputs below are the *translated* factors, over O_K.
   Their constant coefficients are the corresponding target values. -/

def val (v : Place K) : RingSeminorm (𝓞 K) where
  toFun x := v.abv (x : K)
  map_zero' := by simp
  neg' := by intro x; simp
  add_le' := by intro x y; simpa using map_add_le_add v.abv (x : K) (y : K)
  mul_le' := by intro x y; simp

def radius (u : ℝ) : σ → ℝ≥0 := fun _ => ⟨exp (-u), (exp_pos _).le⟩

lemma rad_coeff (d : σ →₀ ℕ) (u : ℝ) :
    radiusWeight (radius u) d = exp (-(d.degree : ℝ) * u) := by
  rw [neg_mul, ← mul_neg, exp_nat_mul]
  exact radiusWeight_const ⟨exp (-u), (exp_pos _).le⟩ d

lemma shrink (v : Place K) (p : MvPolynomial σ (𝓞 K))
    {u : ℝ} (hu : 0 ≤ u) :
    l1 (val v) (radius u) p ≤ l1 (val v) 1 p := by
  rw [l1_apply, l1_apply_one]
  refine Finset.sum_le_sum fun d _ => mul_le_of_le_one_right (apply_nonneg _ _) ?_
  rw [rad_coeff, exp_le_one_iff, neg_mul]
  exact neg_nonpos.mpr (by positivity)

/-- Shrinking the Taylor radius saves u on a factor whose constant term
    is smaller by exp u. We pay one unit of log mass for the split. -/
lemma discount (v : Place K) (p : MvPolynomial σ (𝓞 K))
    {A u : ℝ} (hu : 0 ≤ u) (hp : l1 (val v) 1 p ≤ exp A)
    (hc : val v (constantCoeff p) ≤ exp (A-u)) :
    l1 (val v) (radius u) p ≤ exp (A+1-u) := by
  classical
  have h : l1 (val v) (radius u) p ≤ exp (-u) * l1 (val v) 1 p + exp (A-u) := by
    rw [l1_apply, l1_apply_one, Finset.mul_sum]
    have c : (∑ d ∈ p.support, if d = 0 then exp (A-u) else 0) ≤ exp (A-u) := by
      rw [Finset.sum_ite_eq']
      split <;> first | exact le_rfl | exact (exp_pos _).le
    refine le_trans ?_ (add_le_add le_rfl c)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    split
    · subst d
      rw [radiusWeight_zero, mul_one]
      rw [constantCoeff_eq] at hc
      exact hc.trans (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le (apply_nonneg _ _)))
    · next hd =>
      rw [add_zero, mul_comm (exp _), rad_coeff, neg_mul, ← mul_neg, exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_of_le_one (exp_pos _).le (exp_le_one_iff.mpr (by linarith))
          (mt d.degree_eq_zero_iff.mp hd)) (apply_nonneg _ _)
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hp (exp_pos _).le) le_rfl).trans ?_)
  rw [← exp_add, show -u+A=A-u by ring, show A+1-u=A-u+1 by ring, exp_add]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (A-u)).le]

variable {E T J : ℕ} {ε : ℝ}
abbrev powers (ε : ℝ) (T J : ℕ) (g : Fin E → MvPolynomial σ (𝓞 K)) :=
  ∏ x, g x ^ quota' ε T J x

lemma l1_powers (v : Place K) (r : σ → ℝ≥0) (g : Fin E → MvPolynomial σ (𝓞 K))
    {A : Fin E → ℝ} (hg : ∀ x, l1 (val v) r (g x) ≤ exp (A x)) :
    l1 (val v) r (powers ε T J g) ≤ exp (∑ x, (quota' ε T J x : ℝ) * A x) := by
  classical
  unfold powers
  induction (Finset.univ : Finset (Fin E)) using Finset.induction_on with
  | empty => simp [show val v 1 = 1 by change v.abv ((1 : 𝓞 K) : K) = 1; simp]
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, exp_add, exp_nat_mul]
    refine (map_mul_le_mul ..).trans (mul_le_mul ?_ ih (apply_nonneg _ _) (by positivity))
    by_cases h : quota' ε T J x = 0
    · simp [h, show val v 1 = 1 by change v.abv ((1 : 𝓞 K) : K) = 1; simp]
    exact (map_pow_le_pow _ _ h).trans (pow_le_pow_left₀ (apply_nonneg _ _) (hg x) _)

lemma retained (hε' : 0 ≤ ε)
    (hJ : 3 * (J : ℝ) + 1 ≤ ε * T) (x : Fin E) (htop : 300 ≤ powIdx x) :
    (0.498 - 3*ε) * T * powIdx x ≤ (quota' ε T J x : ℝ) - J := by
  have h : 300 ≤ (powIdx x : ℝ) := by exact_mod_cast htop
  have hq : (quota ε T x : ℝ) ≤ (quota' ε T J x : ℝ) + 2 * J := by
    exact_mod_cast (by unfold quota'; omega : quota ε T x ≤ quota' ε T J x + 2 * J)
  unfold quota at hq
  have z := (Nat.lt_floor_add_one ((T : ℝ) * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x))).le
  have ht := Nat.cast_nonneg (α := ℝ) T
  linarith only [hq, z, hJ, ht, mul_nonneg hε' ht,
    mul_le_mul_of_nonneg_right h ht, mul_le_mul_of_nonneg_right h (mul_nonneg hε' ht)]

/-- A coefficient at order ≤ J pays at most J times the radius loss.
    This proves the archimedean discount after summing all Taylor terms. -/
theorem archRow (v : Place K) (g : Fin E → MvPolynomial σ (𝓞 K))
    (p : MvPolynomial σ (𝓞 K)) (d : σ →₀ ℕ) (hd : d.degree ≤ J)
    (hε : 0 ≤ ε) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T)
    (x : Fin E) (htop : 300 ≤ powIdx x)
    {A : Fin E → ℝ} {B u H : ℝ} (hu : 0 ≤ u)
    (hcost : (∑ i, (quota' ε T J i : ℝ) * (A i + 1)) + B ≤ T * (1.001 * H))
    (hg : ∀ i, l1 (val v) 1 (g i) ≤ exp (A i))
    (hp : l1 (val v) 1 p ≤ exp B)
    (hc : val v (constantCoeff (g x)) ≤ exp (A x - u)) :
    v.abv ((coeff d (powers ε T J g * p) : 𝓞 K) : K) ≤
       exp (T * (1.001 * H - (0.498 - 3*ε) * (powIdx x * u))) := by
  have hl (i) : l1 (val v) (radius u) (g i) ≤ exp (A i + 1 - if i=x then u else 0) := by
    split
    · next h => subst i; exact discount v _ hu (hg _) hc
    · exact (shrink v _ hu).trans ((hg _).trans (exp_le_exp.mpr (by linarith)))
  have step := (coeff_weight_le_l1 (val v) (radius u) d (powers ε T J g * p)).trans
    ((map_mul_le_mul ..).trans (mul_le_mul (l1_powers v _ _ hl)
      ((shrink v p hu).trans hp) (apply_nonneg _ _) (exp_pos _).le))
  rw [rad_coeff, ← exp_add] at step
  refine le_of_mul_le_mul_right (step.trans ?_) (exp_pos _)
  rw [← exp_add, exp_le_exp]
  simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hd' : (d.degree : ℝ) ≤ J := by exact_mod_cast hd
  linear_combination hcost + u * retained hε hJ x htop + u * hd'

lemma finiteCost (hε : 0 ≤ ε)
    (hJ : 3 * (J : ℝ) + 1 ≤ ε * T)
    (w : Fin E → ℝ) (hw : ∀ x, 0 ≤ w x) {R : ℝ}
    (overhead : ∑ x, w x ≤ R + (∑ x, (powIdx x : ℝ) * w x) / 300) :
    T * ((0.498 - 3*ε) * (∑ x, (powIdx x : ℝ) * w x) - R/2) ≤
    ∑ x, (remain ε T J x : ℝ) * w x := by
  have low := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_right (remain_lb hε hJ x) (hw x)
  simp only [mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at low
  have hm : 0 ≤ ∑ x, (powIdx x : ℝ) * w x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i)
  have tt := Nat.cast_nonneg (α := ℝ) T
  nlinarith only [low, mul_le_mul_of_nonneg_left overhead tt,
     mul_nonneg tt hm]

theorem finiteRow (v : FinPlace K) (g : Fin E → MvPolynomial σ (𝓞 K))
    (p : MvPolynomial σ (𝓞 K)) (d : σ →₀ ℕ) (hd : d.degree ≤ J)
    (hε : 0 ≤ ε) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T)
    (w : Fin E → ℝ) (hw : ∀ x, 0 ≤ w x) {R : ℝ}
    (overhead : ∑ x, w x ≤ R + (∑ x, (powIdx x : ℝ) * w x) / 300)
    (hg : ∀ x, v.abv ((constantCoeff (g x) : 𝓞 K) : K) ≤ exp (-w x)) :
    v.abv ((coeff d (powers ε T J g * p) : 𝓞 K) : K) ≤
       exp (T * (-(0.498 - 3*ε) * (∑ x, (powIdx x : ℝ) * w x) + R/2)) := by
  obtain ⟨z,hz⟩ := Residual.dvd_coeff_prod_pow_mul Finset.univ g (quota' ε T J) p d hd
  unfold powers
  rw [hz]
  change v.abv (algebraMap (𝓞 K) K (_ * z)) ≤ _
  rw [map_mul, map_mul]
  refine (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one z)).trans ?_
  have lo := finiteCost hε hJ w hw overhead
  refine le_trans ?_ (exp_le_exp.mpr (show -(∑ x, (remain ε T J x : ℝ) * w x) ≤ _ by
    linear_combination lo))
  rw [← Finset.sum_neg_distrib, exp_sum]
  rw [map_prod, map_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun i _ => ?_)
  rw [map_pow, map_pow, ← mul_neg, exp_nat_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) (hg _) _

/-- The cost of grouping the prime power t carried by a block. The standard
    grouped factorization can be chosen independently at each prime. -/
theorem groupAt (hE : 300 ≤ E) (t : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ m : Fin E → ℕ, (∑ i, powIdx i * m i) = t ∧
      (∑ i, (m i : ℝ) * L) ≤ (if t = 0 then 0 else L) +
        (∑ i, (powIdx i : ℝ) * (m i * L)) / 300 := by
  have he : 0 < E := by omega
  let top : Fin E := ⟨E-1, by omega⟩
  have htop : powIdx top = E := Nat.sub_add_cancel he
  cases t with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ k =>
    let q := k / E
    let j : Fin E := ⟨k % E, k.mod_lt he⟩
    let m := fun i => (if i = top then q else 0) + (if i = j then 1 else 0)
    have hm : (∑ i, powIdx i * m i) = k+1 := by
      simp [m, mul_add, mul_ite, Finset.sum_add_distrib, htop]
      change E * q + (k % E + 1) = k + 1
      rw [← add_assoc, Nat.div_add_mod]
    have hc : (∑ i, m i) = q+1 := by simp [m, Finset.sum_add_distrib]
    refine ⟨m, hm, ?_⟩
    simp only [← mul_assoc, ← Finset.sum_mul, ← Nat.cast_mul, ← Nat.cast_sum, hm, hc,
      Nat.succ_ne_zero, ite_false]
    have hq : 300 * q ≤ k := (Nat.mul_le_mul_right q hE).trans (Nat.mul_div_le k E)
    have hq' : 300 * (q : ℝ) ≤ k := by exact_mod_cast hq
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hq' hL, hL]

def logs (a : Fin 3 → K) (v : Place K) : ℝ :=
  log (v.abv (a 0)) + log (v.abv (a 1)) + log (v.abv (a 2))

lemma logMean (a : Fin 3 → K) : HasMean (logs a) 0 := by
  unfold logs
  simpa only [add_zero, abv_place] using
    (((hasMean_log (P := Place K) (a 0)).add (hasMean_log (a 1))).add (hasMean_log (a 2)))

lemma triangleLower (v : InfinitePlace K) (a : Fin 3 → K) (ha : a 0 + a 1 = a 2)
    {H : ℝ} (hn : 0 ≤ H) (hm : max (v (a 0)) (v (a 1)) = exp H) :
    ∃ i : Fin 3, 0 ≤ H + 1 - log (v (a i)) ∧
      2 * H - 2 + log (v (a i)) ≤ logs a (.inf v) := by
  have half (x : K) (hx : exp H ≤ v x + v x) : H-1 ≤ log (v x) := by
    have hp := exp_pos H
    refine (le_log_iff_exp_le (by linarith)).mpr ?_
    rw [exp_sub, div_le_iff₀ (exp_pos _)]
    nlinarith only [hx, mul_le_mul_of_nonneg_left (add_one_le_exp 1) (show 0 ≤ v x by linarith)]
  have haut (x : K) (hx : v x ≤ exp H + exp H) (hn : 0 ≤ H) : log (v x) ≤ H+1 := by
    by_cases h : v x = 0
    · rw [h, log_zero]; linarith
    refine (log_le_iff_le_exp (lt_of_le_of_ne (apply_nonneg v _) (Ne.symm h))).mpr ?_
    rw [exp_add]
    nlinarith only [hx, mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos H).le]
  have h₀ := (le_max_left ..).trans hm.le
  have h₁ := (le_max_right ..).trans hm.le
  have h₂ : v (a 2) ≤ exp H + exp H := by
    rw [← ha]
    exact (map_add_le_add (Place.inf v).abv _ _).trans (add_le_add h₀ h₁)
  have h₀' : v (a 0) ≤ v (a 2) + v (a 1) := by
    rw [← ha]
    simpa using! (map_add_le_add (Place.inf v).abv (a 0 + a 1) (-(a 1)))
  have h₁' : v (a 1) ≤ v (a 2) + v (a 0) := by
    rw [← ha, add_comm (a 0)]
    simpa using! (map_add_le_add (Place.inf v).abv (a 1 + a 0) (-(a 0)))
  unfold logs
  rw [Place.abv_inf]
  change ∃ i : Fin 3, _ ∧ _ ≤ log (v (a 0)) + log (v (a 1)) + log (v (a 2))
  by_cases h0 : exp H ≤ v (a 0) + v (a 0)
  · by_cases h1 : exp H ≤ v (a 1) + v (a 1)
    · exact ⟨2, sub_nonneg.mpr (haut _ h₂ hn), by linarith only [half _ h0, half _ h1]⟩
    · have h2 : exp H ≤ v (a 2) + v (a 2) := by
        rcases max_choice (v (a 0)) (v (a 1)) with m|m <;> linarith
      exact ⟨1, sub_nonneg.mpr (haut _ (by linarith [exp_pos H]) hn), by
        linarith only [half _ h0, half _ h2]⟩
  · have h1 : exp H ≤ v (a 1) + v (a 1) := by
      rcases max_choice (v (a 0)) (v (a 1)) with m|m <;> linarith [exp_pos H]
    have h2 : exp H ≤ v (a 2) + v (a 2) := by
      rcases max_choice (v (a 0)) (v (a 1)) with m|m <;> linarith
    exact ⟨0, sub_nonneg.mpr (haut _ (by linarith [exp_pos H]) hn), by
      linarith only [half _ h1, half _ h2]⟩

/-- All archimedean growth input is at the level of the translated factors
   and one translated monomial. The cost bound pays an extra unit per factor. -/
def ArchData (g : Fin E → MvPolynomial σ (𝓞 K))
    (p : MvPolynomial σ (𝓞 K)) (x : Fin E) (ε : ℝ) (T J : ℕ)
    (v : InfinitePlace K) (H D : ℝ) : Prop :=
  ∃ (A : Fin E → ℝ) (B : ℝ),
    (∑ i, (quota' ε T J i : ℝ) * (A i + 1)) + B ≤ T * (1.001 * H) ∧
    (∀ i, l1 (val (.inf v)) 1 (g i) ≤ exp (A i)) ∧
    l1 (val (.inf v)) 1 p ≤ exp B ∧
    val (.inf v) (constantCoeff (g x)) ≤ exp (A x - D / powIdx x)

/-- Local-to-global saving in the exact form required by the one-target price
    theorem. The finite log masses w are in units of the place's absolute
    value. Their sum is controlled by the radical charge at that place. -/
theorem saves {S : Scale} {L : Type} (D : LooseProbeData K S L) (i : L)
    (a : Fin 3 → K) (ha : a 0 + a 1 = a 2)
    (rad : Place K → ℝ) {R H : ℝ} (hr : HasMean rad R)
    (radInf : ∀ v, rad (.inf v) = 0) (bad : R ≤ (0.982 - 18*ε) * H)
    (hH : 1000 ≤ H) (height : D.h i = T * H)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/100) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T)
    (x : Fin E) (htop : 300 ≤ powIdx x)
    (idx : Fin 3 → D.Alt)
    (g : Fin 3 → Fin E → MvPolynomial σ (𝓞 K))
    (p : Fin 3 → D.Row → MvPolynomial σ (𝓞 K))
    (d : D.Col → σ →₀ ℕ) (hd : ∀ c, (d c).degree ≤ J)
    (mat : ∀ j r c, D.probe i (idx j) r c = coeff (d c) (powers ε T J (g j) * p j r))
    (balanced : ∀ v : InfinitePlace K, max (v (a 0)) (v (a 1)) = exp H)
    (sizes : ∀ v : InfinitePlace K, ∀ j r,
      ArchData (g j) (p j r) x ε T J v H (H + 1 - log (v (a j))))
    (localMass : ∀ v : FinPlace K, ∃ (j : Fin 3) (w : Fin E → ℝ),
      (∀ y, 0 ≤ w y) ∧
      (∑ y, (powIdx y : ℝ) * w y) = -logs a (.fin v) ∧
      (∑ y, w y) ≤ rad (.fin v) + (∑ y, (powIdx y : ℝ) * w y) / 300 ∧
      ∀ y, v.abv ((constantCoeff (g j y) : 𝓞 K) : K) ≤ exp (-w y)) :
    D.Saves i := by
  have hm := (((hasMean_arch ((1.002 - 3*(0.498 - 3*ε)) * H)).add ((logMean a).const_mul (0.498 - 3*ε))).add
    (hr.const_mul 0.5)).const_mul (T : ℝ)
  refine ⟨_, hm.light, ?_, ?_⟩
  · rw [hm.eq, height, Scale.zeta]
    have hS : 1000 ≤ S.S := (by norm_num : (1000 : ℝ) ≤ 10^10).trans S.hS
    have small : 1 / S.S ≤ (0.001 : ℝ) := by
      rw [div_le_iff₀ (by linarith : 0 < S.S)]
      linarith
    have aux : (1.002 - 3*(0.498 - 3*ε)) * H + (0.498 - 3*ε) * 0 + 0.5 * R ≤ -(1/S.S) * H := by
      nlinarith only [bad, mul_le_mul_of_nonneg_right small (show 0 ≤ H by linarith)]
    rw [mul_left_comm (-(1/S.S))]
    exact mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg _)
  intro place
  cases place with
  | inf v =>
    obtain ⟨j,hdef,hlog⟩ := triangleLower v a ha (by linarith : 0 ≤ H) (balanced v)
    refine ⟨idx j, fun r c => ?_⟩
    obtain ⟨A,B,hcost,hg,hp,hc⟩ := sizes v j r
    have h := archRow (.inf v) (g j) (p j r) (d c) (hd c) hε hJ x htop
      (div_nonneg hdef (Nat.cast_nonneg _)) hcost hg hp hc
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (powIdx_pos x).ne')] at h
    rw [mat, arch_eq (v := Place.inf v) rfl, radInf]
    refine h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    have hp : 0 ≤ 0.498 - 3*ε := by linarith only [hε']
    linarith only [mul_le_mul_of_nonneg_left hlog hp, hε, hH]
  | fin v =>
    obtain ⟨j,w,hw,he,ho,hg⟩ := localMass v
    refine ⟨idx j, fun r c => ?_⟩
    have h := finiteRow v (g j) (p j r) (d c) (hd c) hε hJ w hw ho hg
    rw [he] at h
    rw [mat, arch_eq_zero (v := Place.fin v) (Place.not_isInf_fin v)]
    refine h.trans (exp_le_exp.mpr (le_of_eq ?_))
    ring

#print axioms groupAt
#print axioms saves
end LucasTail.Probe
