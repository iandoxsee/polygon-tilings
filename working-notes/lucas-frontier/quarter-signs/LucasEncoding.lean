import LucasRounding

noncomputable section
namespace Granville.FieldData
open Real NumberField LucasContact BoxSplit MvPolynomial
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes

variable {K : Type} [Field K] [NumberField K] {P Q : ℤ} {m : ℕ}
variable (a : FieldData P Q m K)

/-- The fixed rounding loss at each division is absorbed by a constant
    reserve in the quotient bound. This is uniform in the number of digits. -/
lemma expansion (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m)))
    {R : ℕ} (hr : 2 ≤ R) {B : ℝ} (hb : (Module.finrank ℚ K:ℝ)*exp (ht a.g) ≤ B)
    {n : ℕ} (hn : 0 < n) (x : 𝓞 K) (h : ∀ v : InfinitePlace K, v (x:K) ≤ (R:ℝ)^n + 2*B) :
    ∃ d : Fin n → 𝓞 K, (∑ j, d j * (R:𝓞 K)^j.val) = x ∧
      ∀ (v : InfinitePlace K) j, v (d j:K) ≤ R*(1+2*B) := by
  have b0 : 0 ≤ B := le_trans (by positivity) hb
  have r2 : (2:ℝ) ≤ R := by exact_mod_cast hr
  have rb : 2*B ≤ R*B := mul_le_mul_of_nonneg_right r2 b0
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    refine ⟨fun _ => x, by simp, fun v _ => ?_⟩
    have w := h v
    rw [pow_one] at w
    linarith only [w,rb,b0]
  | succ n hn ih =>
    obtain ⟨u,⟨y,hy⟩,bu⟩ := a.residues hp hm span (show 0 < R by omega) x
    have small (v : InfinitePlace K) : v (u:K) ≤ R*B :=
      (bu v).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
    have step (v : InfinitePlace K) : v (y:K) ≤ (R:ℝ)^n + 2*B := by
      have hxy : (x:K)-u = (R:K)*(y:K) := by
        exact_mod_cast congrArg (algebraMap (𝓞 K) K) hy
      have h1 := (map_sub_le_add v.val (x:K) (u:K)).trans (add_le_add (h v) (small v))
      change v ((x:K)-u) ≤ _ at h1
      rw [hxy, map_mul, InfinitePlace.map_natCast, pow_succ] at h1
      exact le_of_mul_le_mul_left (by linarith only [h1, rb]) (by linarith only [r2] : (0:ℝ)<R)
    obtain ⟨d,de,ds⟩ := ih y step
    refine ⟨Fin.cons u d, ?_, fun v j => ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one,
        Fin.cons_succ, Fin.val_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul, de]
      linear_combination -hy
    · cases j using Fin.cases with
      | zero => rw [Fin.cons_zero]; linarith only [small v, rb, b0, r2]
      | succ j => rw [Fin.cons_succ]; exact ds v j

/-- Simultaneously encode all integral factors in the prescribed digit form,
    using a single base, including the case of unused storage coordinates. -/
theorem encode (hp : Admissible P Q) (hm : 0 < m)
    (span : ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:K) a.z m)))
    (p : Setup) (c : p.par.Code)
    {R : ℕ} (hr : 2 ≤ R) {B : ℝ} (hb : (Module.finrank ℚ K:ℝ)*exp (ht a.g) ≤ B)
    (f : Fin 3 → Fin p.par.E → 𝓞 K)
    (h : ∀ i j, ∀ v : InfinitePlace K, v (f i j:K) ≤ (R:ℝ)^(len c i j)) :
    ∃ z : p.par.Axis → 𝓞 K, (∀ i j, value z ((digitForm c).g i j) = f i j) ∧
      ∀ (v : InfinitePlace K) j, v (z j:K) ≤ R*(1+2*B) := by
  have b0 : 0 ≤ B := le_trans (by positivity) hb
  choose d de ds using fun i j => a.expansion hp hm span hr hb
    (show 0 < len c i j from Nat.succ_pos _) (f i j) (fun v =>
       (h i j v).trans (le_add_of_nonneg_right (by positivity)))
  let z : p.par.Axis → 𝓞 K
    | none => R
    | some (i,j,u) => if e : u.val < len c i j then d i j ⟨u.val,e⟩ else 0
  refine ⟨z, fun i j => ?_, fun v j => ?_⟩
  · change value z (Digits.poly none (coord c i j)) = _
    simp only [value, Digits.poly, map_sum, map_mul, map_pow, eval₂Hom_X']
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (de i j)
    change (if e : u.val < len c i j then d i j ⟨u.val,e⟩ else 0) * (R:𝓞 K)^u.val = _
    rw [dite_eq_left u.isLt]
  · rcases j with _ | ⟨i,l,u⟩
    · change v (((R:𝓞 K)):K) ≤ _
      push_cast
      rw [InfinitePlace.map_natCast]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
    · change v ((↑(if e : u.val < len c i l then d i l ⟨u.val,e⟩ else 0)):K) ≤ _
      split
      · exact ds i l v _
      · push_cast
        rw [map_zero]
        positivity
#print axioms encode
end Granville.FieldData
