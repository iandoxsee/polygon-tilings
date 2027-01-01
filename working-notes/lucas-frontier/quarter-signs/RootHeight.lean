import Mathlib.Analysis.Complex.ExponentialBounds
import Construction

open NumberField Real
noncomputable section
namespace Granville
variable {F : Type} [Field F] [NumberField F]
variable {P Q : ℤ}

lemma local_max (hp : IsCoprime P Q) {a b : 𝓞 F}
    (s : (P:F) = (a:F)+b) (p : (Q:F) = (a:F)*b) (v : SpecF F) :
    max (av v (a:F)) (av v (b:F)) = 1 := by
  have ha : av v (a:F) ≤ 1 := FinitePlace.norm_le_one F v a
  have hb : av v (b:F) ≤ 1 := FinitePlace.norm_le_one F v b
  apply le_antisymm (max_le ha hb)
  by_contra! ht
  have u : (ell v:ℤ) ∣ P := (contract v P).mp (by
    rw [s]
    exact lt_of_le_of_lt (FinitePlace.add_le _ _ _) ht)
  have w : (ell v:ℤ) ∣ Q := (contract v Q).mp (by
    rw [p,map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (apply_nonneg _ _) hb)
      ((le_max_left _ _).trans_lt ht))
  have h := hp.isUnit_of_dvd' u w
  have d : (ell v : ℤ) ∣ (1:ℤ) := h.dvd
  have d' : ell v ∣ 1 := by exact_mod_cast d
  exact (prime v).1.ne' (Nat.eq_one_of_dvd_one d')

lemma swap_max {a b c d : ℂ} (hs : a+b=c+d) (hp : a*b=c*d) :
    max ‖a‖ ‖b‖ = max ‖c‖ ‖d‖ := by
  have t : (a-c)*(a-d) = 0 := by
    calc
      _ = a*(a+b-(c+d)) - (a*b-c*d) := by ring
      _ = 0 := by rw [hs,hp]; ring
  rcases mul_eq_zero.mp t with e|e
  · have e' := sub_eq_zero.mp e
    rw [e'] at hs ⊢
    rw [add_left_cancel hs]
  · have e' := sub_eq_zero.mp e
    rw [e',add_comm] at hs
    rw [e',add_right_cancel hs, max_comm]

lemma inf_max {a b : F} (s : (P:F) = a+b) (p : (Q:F) = a*b) (v w : InfinitePlace F) :
    max (v a) (v b) = max (w a) (w b) := by
  simp only [← InfinitePlace.norm_embedding_eq]
  apply swap_max
  · rw [← map_add,← map_add,← s,map_intCast,map_intCast]
  · rw [← map_mul,← map_mul,← p,map_intCast,map_intCast]

lemma max_two (f : F → ℝ) (a b : F) :
    (⨆ i : Fin 2, f (![a,b] i)) = max (f a) (f b) := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact max_le (Finite.le_ciSup (fun i : Fin 2 => f (![a,b] i)) 0) (Finite.le_ciSup (fun i : Fin 2 => f (![a,b] i)) 1)

lemma root_height (hp : IsCoprime P Q) {a b : 𝓞 F} (hb : (b:F) ≠ 0)
    (s : (P:F) = (a:F)+b) (p : (Q:F) = (a:F)*b) (v : InfinitePlace F) :
    ht ((a:F)/b) = log (max (v (a:F)) (v (b:F))) := by
  classical
  have hn : (![(a:F),(b:F)] : Fin 2 → F) ≠ 0 := fun h => hb (congrFun h 1)
  have hi (w : InfinitePlace F) : (⨆ i, w (![(a:F),(b:F)] i)) =
      max (v (a:F)) (v (b:F)) := (max_two w _ _).trans (inf_max s p w v)
  have hf (w : FinitePlace F) : (⨆ i, w (![(a:F),(b:F)] i)) = 1 := by
    rw [max_two]
    simpa [av] using local_max hp s p w.maximalIdeal
  have hd : (Module.finrank ℚ F:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  rw [ht, Height.logHeight₁_div_eq_logHeight, Height.logHeight_eq_log_mulHeight,
    NumberField.mulHeight_eq hn]
  simp only [hi, hf, finprod_one, mul_one, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, log_pow, mul_div_cancel_left₀ _ hd]

lemma int_ht (z : ℤ) (hz : z ≠ 0) : ht (z:F) = log |(z:ℝ)| := by
  have hf (w : FinitePlace F) : log⁺ (w (z:F)) = 0 := by
    have h : w (z:F) ≤ 1 := by simpa [av] using av_int w.maximalIdeal z
    rw [posLog_eq_log_max_one, max_eq_left h, log_one]
    exact apply_nonneg _ _
  have hi (w : InfinitePlace F) : log⁺ (w (z:F)) = log |(z:ℝ)| := by
    rw [InfinitePlace.map_intCast, Int.norm_eq_abs, posLog_eq_log_max_one,
      max_eq_right (by exact_mod_cast Int.one_le_abs hz)]
    exact abs_nonneg _
  have hd : (Module.finrank ℚ F:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  rw [ht, NumberField.logHeight₁_eq]
  simp only [hf, hi, finsum_zero, add_zero, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq, mul_div_cancel_left₀ _ hd]

lemma six_lower (hp : Admissible P Q) (hq : |Q| < 2) :
    16 ≤ |(P^2-2*Q)^3-3*Q^2*(P^2-2*Q)| := by
  obtain ⟨pn,qn,_,disc,reg⟩ := hp
  rw [abs_lt] at hq
  have q : Q = 1 ∨ Q = -1 := by omega
  have e : 3 ≤ P^2-2*Q := by
    rcases q with rfl|rfl
    · have ne := reg 3 (by decide)
      have z : LayerPrimitive.U P 1 3 = P^2-1 := by
        norm_num [LayerPrimitive.U]; ring
      rw [z] at ne
      have t : P ≤ -3 ∨ 3 ≤ P := by
        by_contra! h
        obtain ⟨h1,h2⟩ := h
        interval_cases P <;> norm_num at *
      rcases t with t|t <;> nlinarith
    · have : P ≤ -1 ∨ 1 ≤ P := by omega
      rcases this with t|t <;> nlinarith
  have q2 : Q^2 = 1 := by rcases q with rfl|rfl <;> decide
  rw [q2]
  have aux (u : ℤ) (h : 3 ≤ u) : 16 ≤ |u^3-3*1*u| := by
    apply le_trans _ (le_abs_self _)
    nlinarith [mul_nonneg (show 0 ≤ u-3 by omega) (show 0 ≤ u^2+3*u+6 by nlinarith)]
  exact aux _ e

lemma roots_lower (hp : Admissible P Q) {a b : F} (s : (P:F) = a+b)
    (p : (Q:F) = a*b) (v : InfinitePlace F) :
    2 ≤ (max (v a) (v b))^2 := by
  let M := max (v a) (v b)
  have ha : v a ≤ M := le_max_left _ _
  have hb : v b ≤ M := le_max_right _ _
  rcases le_or_gt 2 |Q| with h|h
  · have h' : 2 ≤ v (Q:F) := by rw [InfinitePlace.map_intCast,Int.norm_eq_abs]; exact_mod_cast h
    rw [p,map_mul] at h'
    rw [sq]
    exact h'.trans (mul_le_mul ha hb (apply_nonneg _ _) ((apply_nonneg _ _).trans ha))
  · let r : ℤ := (P^2-2*Q)^3-3*Q^2*(P^2-2*Q)
    have e : (r:F) = a^6+b^6 := by
      unfold r
      push_cast
      rw [s,p]
      ring
    have he : 16 ≤ v (r:F) := by
      rw [InfinitePlace.map_intCast,Int.norm_eq_abs]
      exact_mod_cast six_lower hp h
    rw [e] at he
    have h' := he.trans (v.val.add_le (a^6) (b^6))
    change 16 ≤ v (a^6) + v (b^6) at h'
    rw [map_pow,map_pow] at h'
    have h6 : 8 ≤ M^6 := by
      linarith [pow_le_pow_left₀ (apply_nonneg _ _) ha 6,pow_le_pow_left₀ (apply_nonneg _ _) hb 6]
    change 2 ≤ M^2
    by_contra! ht
    have := pow_lt_pow_left₀ ht (sq_nonneg M) (show 3 ≠ 0 by decide)
    rw [← pow_mul] at this
    exact this.not_ge (by norm_num; exact h6)

lemma bad_height (hp : Admissible P Q) {a b : 𝓞 F} (hb : (b:F) ≠ 0)
    (s : (P:F) = (a:F)+b) (p : (Q:F) = (a:F)*b)
    (n : ℕ) (hn : 0 < n) :
    ht (badNumber P Q n : F) ≤ log (8*n : ℝ)+4*ht ((a:F)/b) := by
  let v := Classical.arbitrary (InfinitePlace F)
  let M := max (v (a:F)) (v (b:F))
  have ha : v (a:F) ≤ M := le_max_left _ _
  have hb' : v (b:F) ≤ M := le_max_right _ _
  have hm : 0 < M := (show 0 < v (b:F) by exact v.val.pos hb).trans_le hb'
  have boundQ : v (Q:F) ≤ M^2 := by
    rw [p,map_mul,sq]
    exact mul_le_mul ha hb' (apply_nonneg _ _) hm.le
  have boundD : v ((P^2-4*Q : ℤ):F) ≤ (2*M)^2 := by
    have eq : ((P^2-4*Q : ℤ):F) = ((a:F)-b)^2 := by push_cast; rw [s,p]; ring
    rw [eq,map_pow]
    apply pow_le_pow_left₀ (apply_nonneg _ _)
    rw [sub_eq_add_neg]
    apply le_trans (show v ((a:F)+ -(b:F)) ≤ v (a:F) + v (-(b:F)) from v.val.add_le _ _)
    rw [show v (-(b:F)) = v (b:F) from map_neg_eq_map v.val _]
    linarith
  rw [InfinitePlace.map_intCast,Int.norm_eq_abs] at boundQ boundD
  have nb : badNumber P Q n ≠ 0 := mul_ne_zero (mul_ne_zero (by positivity) hp.2.1) hp.2.2.2.1
  have bound : |(badNumber P Q n:ℝ)| ≤ 8*n*M^4 := by
    unfold badNumber
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg (by positivity)]
    calc
      _ ≤ 2*n*M^2*(2*M)^2 := mul_le_mul (mul_le_mul_of_nonneg_left boundQ (by positivity))
        boundD (by positivity) (by positivity)
      _ = _ := by ring
  rw [int_ht _ nb, root_height hp.2.2.1 hb s p v]
  apply (log_le_log (by exact abs_pos.mpr (by exact_mod_cast nb)) bound).trans
  rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat]

lemma lower_height (hp : Admissible P Q) {a b : 𝓞 F} (hb : (b:F) ≠ 0)
    (s : (P:F) = (a:F)+b) (p : (Q:F) = (a:F)*b) :
    1/3 ≤ ht ((a:F)/b) ∧ log 2 ≤ 2 * ht ((a:F)/b) := by
  let v := Classical.arbitrary (InfinitePlace F)
  rw [root_height hp.2.2.1 hb s p v]
  have h := log_le_log (by norm_num) (roots_lower hp s p v)
  rw [log_pow, Nat.cast_ofNat] at h
  exact ⟨by linarith [Real.log_two_gt_d9],h⟩

lemma ratio_nontorsion (hp : Admissible P Q) {a b : F}
    (s : (P:F) = a+b) (p : (Q:F) = a*b) (hb : b ≠ 0) (i : ℕ) (hi : 0 < i) :
    (a/b)^i ≠ 1 := by
  intro he
  rw [div_pow] at he
  have eq := (div_eq_one_iff_eq (pow_ne_zero i hb)).mp he
  have h : (a-b)*(LayerPrimitive.U P Q i : F) = a^i-b^i := LucasContact.binet a b s p i
  rw [eq, sub_self] at h
  rcases mul_eq_zero.mp h with h|h
  · have t : ((P^2-4*Q : ℤ):F) = 0 := by
      push_cast
      rw [s,p,sub_eq_zero.mp h]
      ring
    exact hp.2.2.2.1 (by exact_mod_cast t)
  exact hp.2.2.2.2 i hi (by exact_mod_cast h)

#print axioms lower_height
#print axioms bad_height
#print axioms ratio_nontorsion
end Granville

