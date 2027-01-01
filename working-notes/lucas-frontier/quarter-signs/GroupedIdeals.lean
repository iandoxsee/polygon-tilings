import ProbeSaving
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import Mathlib.RingTheory.DedekindDomain.Factorization

/- Prime ideal grouping and finite place savings for a coprime triple. -/
noncomputable section
namespace Granville
open Real NumberField Filter
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.Transcendence.Arith
open LucasTail.Probe
open IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] {E : ℕ}

private def ordP (v : FinPlace K) (x : 𝓞 K) :=
  multiplicity v.asIdeal (Ideal.span {x})

private lemma ordP_abv (v : FinPlace K) {x : 𝓞 K} (hx : x ≠ 0) :
    v.abv (x:K) = v.step ^ (-((ordP v x):ℤ)) := by
  rw [v.abv_eq_step_zpow_iff,RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity hx]
  rfl

private lemma ordP_log (v : FinPlace K) {x : 𝓞 K} (hx : x ≠ 0) :
    -log (v.abv (x:K)) = (ordP v x:ℝ) * log v.step := by
  rw [ordP_abv v hx, log_zpow, Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg]

private lemma ordP_zero (v : FinPlace K) {x : 𝓞 K} (hx : x ≠ 0)
    (h : v.abv (x:K) = 1) : ordP v x = 0 := by
  have ht := ordP_log v hx
  rw [h,log_one,neg_zero] at ht
  exact_mod_cast (mul_eq_zero.mp ht.symm).resolve_right (log_pos v.one_lt_step).ne'

/-- Simultaneously partition the support of a principal ideal into E
    weighted groups. Members of the grouped ideals can acquire extra
    prime divisors without invalidating the finite-place upper bounds. -/
private theorem oneBlock (x : 𝓞 K) (hx : x ≠ 0) (hE : 300 ≤ E) :
    ∃ I : Fin E → Ideal (𝓞 K), (∀ j, I j ≠ ⊥) ∧
      (∏ j, (I j)^powIdx j) = Ideal.span {x} ∧
      ∀ (v : FinPlace K), v.abv (x:K) ≠ 1 →
        ∃ w : Fin E → ℝ, (∀ j, 0 ≤ w j) ∧
          (∑ j, (powIdx j:ℝ)*w j) = -log (v.abv (x:K)) ∧
          (∑ j, w j) ≤ log v.step + (∑ j, (powIdx j:ℝ)*w j) / 300 ∧
          ∀ j, ∀ f ∈ I j, v.abv (f:K) ≤ exp (-w j) := by
  classical
  have nx : (x:K) ≠ 0 := by exact_mod_cast hx
  have nx' : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hx
  have finite : {v : FinPlace K | v.abv (x:K) ≠ 1}.Finite :=
    eventually_cofinite.mp (Place.eventually_iff_fin.mp (Place.eventually_one nx))
  let S := finite.toFinset
  have inS (v : FinPlace K) : v ∈ S ↔ v.abv (x:K) ≠ 1 := finite.mem_toFinset
  have factors : (∏ v ∈ S, v.asIdeal ^ ordP v x) = Ideal.span {x} := by
    let g : FinPlace K → Ideal (𝓞 K) := fun v => v.asIdeal ^ ordP v x
    have supp : Function.mulSupport g ⊆ S := by
      intro v hv
      refine (inS v).mpr (fun h => hv ?_)
      simp only [g,ordP_zero v hx h,pow_zero]
    exact (finprod_eq_prod_of_mulSupport_subset g supp).symm.trans
      (Ideal.finprod_heightOneSpectrum_pow_multiplicity nx')
  choose m coeff cost using fun v : FinPlace K =>
    groupAt hE (ordP v x) (log v.step) (log_pos v.one_lt_step).le
  let I := fun j => ∏ v ∈ S, v.asIdeal ^ (m v j)
  refine ⟨I,?_,?_,?_⟩
  · intro j
    exact Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ v.ne_bot)
  · unfold I
    simp only [← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_comm]
    refine (Finset.prod_congr rfl (fun v _ => ?_)).trans factors
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    simpa only [mul_comm] using coeff v
  · intro v hv
    refine ⟨fun j => (m v j:ℝ)*log v.step, fun j =>
      mul_nonneg (Nat.cast_nonneg _) (log_pos v.one_lt_step).le, ?_, ?_, ?_⟩
    · rw [ordP_log v hx, ← coeff]
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, mul_assoc]
    · refine (cost v).trans (add_le_add ?_ le_rfl)
      split
      · exact (log_pos v.one_lt_step).le
      · exact le_rfl
    · intro j f hf
      have h : v.asIdeal ^ m v j ∣ I j :=
        Finset.dvd_prod_of_mem (fun u => u.asIdeal ^ m u j) ((inS v).mpr hv)
      have b := (v.mem_pow_iff f (m v j)).mp ((Ideal.dvd_iff_le.mp h) hf)
      refine b.trans_eq ?_
      rw [← exp_log (zpow_pos v.step_pos _),log_zpow, Int.cast_neg,Int.cast_natCast,
        neg_mul]

/-- No finite prime can support more than one of the three entries. -/
private lemma isolated (a : Fin 3 → 𝓞 K) (add : a 0+a 1=a 2)
    (cop : IsCoprime (a 0) (a 1)) (v : FinPlace K)
    (i : Fin 3) (h : v.abv (a i:K) ≠ 1) :
    (∀ j, i ≠ j → v.abv (a j:K) = 1) := by
  have c02 : IsCoprime (a 0) (a 2) := by
    rw [← add, add_comm]
    simpa only [mul_one] using cop.add_mul_left_right 1
  have c12 : IsCoprime (a 1) (a 2) := by
    rw [← add]
    simpa only [mul_one] using cop.symm.add_mul_left_right 1
  intro j ij
  have c : IsCoprime (a i) (a j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact cop | exact cop.symm | exact c02 | exact c02.symm |
        exact c12 | exact c12.symm | exact False.elim (ij rfl)
  have m : a i ∈ v.asIdeal := (v.abv_lt_one_iff _).mp
    ((v.abv_le_one _).lt_of_ne h)
  exact (v.abv_eq_one_iff _).mpr (Ideal.IsPrime.notMem_of_isCoprime_of_mem c m)

/-- Factor all three principal ideals at once. Once f lies in these
    ideals, the local weights are available without any further hypothesis
    on f, even if it is zero or gains common divisors. -/
theorem groupedIdeals (a : Fin 3 → 𝓞 K) (nz : ∀ i, a i ≠ 0)
    (add : a 0 + a 1 = a 2) (cop : IsCoprime (a 0) (a 1)) {E : ℕ} (hE : 300 ≤ E) :
    ∃ I : Fin 3 → Fin E → Ideal (𝓞 K), (∀ i j, I i j ≠ ⊥) ∧
      (∀ i, ∏ j, (I i j) ^ powIdx j = Ideal.span {a i}) ∧
      ∀ f : Fin 3 → Fin E → 𝓞 K, (∀ i j, f i j ∈ I i j) →
        ∀ v : FinPlace K, ∃ (j : Fin 3) (w : Fin E → ℝ),
          (∀ y, 0 ≤ w y) ∧
          (∑ y, (powIdx y : ℝ) * w y) = -logs (fun i => (a i:K)) (.fin v) ∧
          (∑ y, w y) ≤ localRad (fun i => (a i:K)) (.fin v) +
            (∑ y, (powIdx y : ℝ) * w y) / 300 ∧
          ∀ y, v.abv (f j y:K) ≤ exp (-w y) := by
  classical
  choose I nonzero eq weights using fun i => oneBlock (a i) (nz i) hE
  refine ⟨I,nonzero,eq, fun f mem v => ?_⟩
  by_cases all : ∀ i, v.abv (a i:K) = 1
  · refine ⟨0,fun _ => 0, fun _ => le_refl _,?_,?_,?_⟩
    · simp only [logs, Place.abv_fin, all, log_one, mul_zero, Finset.sum_const_zero,
        add_zero, neg_zero]
    · simpa only [mul_zero, Finset.sum_const_zero, zero_div, add_zero] using
        localRad_nonneg (fun i => (a i:K)) (.fin v)
    · intro y
      rw [neg_zero,exp_zero]
      exact v.abv_le_one _
  push Not at all
  obtain ⟨i,hi⟩ := all
  have rest := isolated a add cop v i hi
  obtain ⟨w,pos,total,cost,bound⟩ := weights i v hi
  have eqRad : localRad (fun i => (a i:K)) (.fin v) = log v.step := by
    refine (localRad_eq_step ?_).trans (step_eq_log v)
    intro same
    by_cases h : i = 0
    · exact hi ((same i 1).trans (rest 1 (by rw [h]; decide)))
    · exact hi ((same i 0).trans (rest 0 h))
  refine ⟨i,w,pos,?_,by rw [eqRad]; exact cost,fun y => bound y _ (mem i y)⟩
  rw [total,logs,Place.abv_fin]
  fin_cases i
  · rw [rest 1 (by decide),rest 2 (by decide),log_one,add_zero,add_zero]
    rfl
  · rw [rest 0 (by decide),rest 2 (by decide),log_one,zero_add,add_zero]
    rfl
  · rw [rest 0 (by decide),rest 1 (by decide),log_one,zero_add,zero_add]
    rfl

#print axioms groupedIdeals

end Granville
