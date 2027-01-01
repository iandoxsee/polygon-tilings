import ClearIdeal
import ResidualIntegral
import TargetFactors
import WeightedIdeal

noncomputable section
namespace Granville
open Real NumberField NumberField.InfinitePlace LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.ABC.Rational
variable {K : Type} [Field K] [NumberField K] {E : ℕ}


private lemma expProd (z L : Fin E → ℝ) (nz : ∀ j, 0 ≤ z j)
    (hz : ∀ j, z j ≤ exp (L j)) :
    ∏ j, z j ^ powIdx j ≤ exp (∑ j, (powIdx j:ℝ)*L j) := by
  rw [exp_sum]
  simp only [exp_nat_mul]
  exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg (nz j) _)
    (fun j _ => pow_le_pow_left₀ (nz j) (hz j) _)

private lemma powSum : ∑ j : Fin E, (powIdx j:ℝ) ≤ (E:ℝ)^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun j : Fin E => fun _ => Nat.cast_le (α := ℝ) |>.mpr (powIdx_le j))
  simpa [sq] using h

private lemma singleBlock (a : 𝓞 K) (an : (a:K) ≠ 0)
    (I : Fin E → Ideal (𝓞 K)) (nz : ∀ j, I j ≠ ⊥)
    (eq : ∏ j, I j ^ powIdx j = Ideal.span {a})
    (L : Fin E → InfinitePlace K → ℝ)
    (rows : ∀ j, ∑ v, (v.mult:ℝ)*L j v = log (Ideal.absNorm (I j)))
    (cols : ∀ v, ∑ j, (powIdx j:ℝ)*L j v = log (v (a:K)))
    {F : ℝ} (hf : 1 ≤ F) (disc : rootDiscr K ≤ exp (4*F)) :
    let d := (Module.finrank ℚ K:ℝ)
    let A := 5*d*F*(E:ℝ)^2
    ∃ (r : ℕ) (c : 𝓞 K) (g : Fin E → 𝓞 K), 0 < r ∧ (r:ℝ) ≤ exp A ∧
      (∀ j, g j ∈ I j) ∧
      (c:K) * (↑(∏ j, g j ^ powIdx j):K) = (r:K) * (a:K) ∧
      (∀ v : InfinitePlace K, v (c:K) ≤ exp A) ∧
      ∀ j (v : InfinitePlace K), v (g j:K) ≤ exp (L j v + 5*d*F) := by
  classical
  intro d A
  have hd : 1 ≤ d := by unfold d; exact_mod_cast Module.finrank_pos
  choose u b g _ bp mem id good cap boxes using
    fun j => clearIdeal (I j) (nz j) (L j) (rows j) hf disc
  let c : 𝓞 K := ⟨(a:K) * ∏ j, u j ^ powIdx j, residualIntegral I u a eq good⟩
  have budget : (∑ j : Fin E, (powIdx j:ℝ)) * (5*d*F) ≤ A := by
    unfold A
    rw [mul_comm (5*d*F)]
    exact mul_le_mul_of_nonneg_right powSum (by positivity)
  refine ⟨∏ j, b j ^ powIdx j, c, g, Finset.prod_pos (fun j _ => pow_pos (bp j) _),
    ?_, mem, ?_, ?_, fun j v => (boxes j v).2⟩
  · rw [Nat.cast_prod]
    simp only [Nat.cast_pow]
    apply (expProd (fun j => (b j:ℝ)) (fun _ => 5*d*F) (fun _ => Nat.cast_nonneg _) cap).trans
    rw [← Finset.sum_mul]
    exact exp_le_exp.mpr budget
  · change ((a:K) * ∏ j, u j ^ powIdx j) * _ = _
    rw [RingOfIntegers.coe_eq_algebraMap (∏ j, g j ^ powIdx j), map_prod,
      Nat.cast_prod, mul_comm _ (a:K), mul_assoc]
    simp only [map_pow, Nat.cast_pow, ← Finset.prod_mul_distrib, ← mul_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [mul_comm (u j), ← RingOfIntegers.coe_eq_algebraMap, id]
  · intro v
    change v ((a:K) * ∏ j, u j ^ powIdx j) ≤ _
    rw [map_mul, map_prod]
    simp only [map_pow]
    apply (mul_le_mul_of_nonneg_left (expProd (fun j => v (u j))
      (fun j => -L j v + 5*F) (fun j => v.val.nonneg _) (fun j => (boxes j v).1))
      (v.val.nonneg _)).trans
    conv_lhs => lhs; rw [← exp_log (v.val.pos an)]
    rw [← exp_add, exp_le_exp]
    simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      cols, ← Finset.sum_mul]
    have le : 5*F ≤ 5*d*F := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    change log (v (a:K)) + (-log (v (a:K)) + (∑ j : Fin E, (powIdx j:ℝ)) * (5*F)) ≤ A
    rw [add_neg_cancel_left]
    exact (mul_le_mul_of_nonneg_left le
      (Finset.sum_nonneg (s := Finset.univ) (fun j : Fin E => fun _ =>
        Nat.cast_nonneg (α := ℝ) (powIdx j)))).trans budget

set_option maxHeartbeats 1600000 in
/-- Clear all three entries with the same integer. The degree-one factor
absorbs each residual and its share of the common multiplier. -/
theorem joinFactors (a : Fin 3 → 𝓞 K) (an : ∀ i, (a i:K) ≠ 0)
    (I : Fin 3 → Fin E → Ideal (𝓞 K)) (nz : ∀ i j, I i j ≠ ⊥)
    (eq : ∀ i, ∏ j, I i j ^ powIdx j = Ideal.span {a i})
    (L : Fin 3 → Fin E → InfinitePlace K → ℝ)
    (rows : ∀ i j, ∑ v, (v.mult:ℝ)*L i j v = log (Ideal.absNorm (I i j)))
    (cols : ∀ i v, ∑ j, (powIdx j:ℝ)*L i j v = log (v (a i:K)))
    {F : ℝ} (hf : 1 ≤ F) (disc : rootDiscr K ≤ exp (4*F)) (hE : 0 < E) :
    let U := 100*(E:ℝ)^2*(Module.finrank ℚ K:ℝ)*F
    ∃ (D : ℕ) (f : Fin 3 → Fin E → 𝓞 K), 0 < D ∧ (D:ℝ) ≤ exp U ∧
      (∀ i j, f i j ∈ I i j) ∧
      (∀ i, (↑(∏ j, f i j ^ powIdx j):K) = (D:K) * (a i:K)) ∧
      ∀ i j (v : InfinitePlace K), v (f i j:K) ≤ exp (L i j v + U) := by
  classical
  intro U
  let d : ℝ := Module.finrank ℚ K
  let A := 5*d*F*(E:ℝ)^2
  have hd : 1 ≤ d := by unfold d; exact_mod_cast Module.finrank_pos
  have ha : 5*d*F ≤ A := le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (Nat.one_le_cast.mpr hE))
  have ap : 0 ≤ A := le_trans (by positivity) ha
  have scale : U = 20*A := by unfold U A d; ring
  choose r c g rp rs gm id cs gs using
    fun i => singleBlock (a i) (an i) (I i) (nz i) (eq i) (L i) (rows i) (cols i) hf disc
  let D := ∏ i, r i
  have dp : 0 < D := Finset.prod_pos fun i _ => rp i
  have ds : (D:ℝ) ≤ exp (3*A) := by
    unfold D
    rw [Nat.cast_prod]
    apply (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg (r i)) (fun i _ => rs i)).trans
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_nat_mul]
    norm_num
    exact le_rfl
  choose b hb using fun i => (show ∃ b, D = r i * b from
    Finset.dvd_prod_of_mem r (Finset.mem_univ i))
  let x : Fin E := ⟨0,hE⟩
  have x1 : powIdx x = 1 := rfl
  let t (i : Fin 3) := (b i:𝓞 K) * c i
  let f (i : Fin 3) (j : Fin E) := (if j = x then t i else 1) * g i j
  refine ⟨D,f,dp,ds.trans (exp_le_exp.mpr (by linarith only [ap,scale])),
    fun i j => Ideal.mul_mem_left _ _ (gm i j), ?_, ?_⟩
  · intro i
    have prod : ∏ j, f i j ^ powIdx j = t i * ∏ j, g i j ^ powIdx j := by
      simp only [f, mul_pow, Finset.prod_mul_distrib, ite_pow, one_pow,
        Finset.prod_ite_eq', Finset.mem_univ, ite_true, x1, pow_one]
    rw [prod, RingOfIntegers.coe_eq_algebraMap, map_mul, ← RingOfIntegers.coe_eq_algebraMap (∏ j, g i j ^ powIdx j)]
    unfold t
    rw [map_mul, map_natCast, ← RingOfIntegers.coe_eq_algebraMap, mul_assoc, id i, hb i, Nat.cast_mul]
    ring
  · intro i j v
    have bt : (b i:ℝ) ≤ exp (3*A) := by
      apply le_trans _ ds
      exact_mod_cast Nat.le_of_dvd dp (show b i ∣ D by rw [hb i]; exact dvd_mul_left _ _)
    have ts : v (t i:K) ≤ exp (4*A) := by
      unfold t
      rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast,
        ← RingOfIntegers.coe_eq_algebraMap, map_mul, InfinitePlace.map_natCast,
        show 4*A = 3*A + A by ring, exp_add]
      exact mul_le_mul bt (cs i v) (v.val.nonneg _) (exp_pos _).le
    have it : v (↑(if j = x then t i else 1):K) ≤ exp (4*A) := by
      split
      · exact ts
      · rw [RingOfIntegers.coe_eq_algebraMap, map_one, map_one]
        exact one_le_exp_iff.mpr (by positivity)
    change v ((↑(if j = x then t i else 1):K) * (g i j:K)) ≤ _
    rw [map_mul]
    apply (mul_le_mul it (gs i j v) (v.val.nonneg _) (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    change 4*A + (L i j v + 5*d*F) ≤ _
    linarith only [ha,ap,scale]

#print axioms joinFactors
end Granville
