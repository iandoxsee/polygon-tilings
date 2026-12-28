import FirstPrimes.RefNorm

noncomputable section
namespace FirstPrimes.LucasNorm
open FirstPrimes.PowerBasis FirstPrimes.LucasTarget FirstPrimes.Lucas
open FirstPrimes.TracePlaces FirstPrimes.UnitPoly FirstPrimes.LatticeBridge
open FirstPrimes.ExplicitComparison FirstPrimes.RankFactors FirstPrimes.RefNorm
open Finset

variable {P C : ℤ} {m k j : ℕ} {s : Idx k ≃ ↥(places m)} {T : Z (Idx k)}

theorem right (h : Admissible P C) (a : ℕ) :
    0 < B P C a - 2*coeff C a := by
  cases a with
  | zero =>
    have e : B P C 0 - 2*coeff C 0 = P^2 := by simp [B,coeff,V];ring
    rw [e];exact pow_pos h.pos _
  | succ a =>
    simp only [B,coeff,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,doubling]
    have e := sampled_discriminant P C (2^a)
    have u := CycloOrder.positive h.pos h.disc (by positivity : 0<2^a)
    linarith only [e,mul_pos h.disc (pow_pos u 2)]

theorem positive (h : Admissible P C) (a : ℕ) (m j : ℕ) :
    0 < (B P C a : ℝ) + coeff C a * trace m j := by
  have l : 0 < (B P C a:ℝ) + 2*coeff C a := by exact_mod_cast CycloProduct.side h a
  have r : 0 < (B P C a:ℝ) - 2*coeff C a := by exact_mod_cast right h a
  have a₀ : -2 ≤ trace m j := by unfold trace;linarith [Real.neg_one_le_cos (2*ang m j)]
  have a₁ : trace m j ≤ 2 := by unfold trace;linarith [Real.cos_le_one (2*ang m j)]
  rcases le_total (0:ℝ) (coeff C a) with c|c
  · linarith [mul_le_mul_of_nonneg_left a₀ c]
  · linarith [mul_le_mul_of_nonpos_left a₁ c]

theorem absolute (h : Admissible P C) (a : ℕ) (hm : 3<m) (o : Odd m) (g : Model (θ s) T) :
    (H T (B P C a) (coeff C a)).det.natAbs = part P C (2^a*m) := by
  classical
  have e := CycloProduct.primitive h a (by omega : 1<m) o (prim hm)
  rw [TracePlaces.fold hm o (fun z => (B P C a : ℂ) + coeff C a * z)] at e
  let d := (PowerBasis.A T (B P C a) (coeff C a)).det
  have r : (d:ℝ) = _ := RefNorm.norm g (B P C a) (coeff C a)
  have z : (d:ℂ) = ∏ j ∈ places m, ((B P C a:ℂ)+coeff C a * ↑(trace m j)) := by
    simpa using congrArg Complex.ofReal r
  rw [← z] at e
  have b : d^2 = (RankFactors.A P C (2^a*m))^2 := by exact_mod_cast e
  rw [abs_det g]
  change d.natAbs = _
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ b with f|f <;> simp [f,RankFactors.A]

theorem signed_abs {d : ℤ} {l : ℕ} (e : d.natAbs=l) : d=(l:ℤ) ∨ d= -(l:ℤ) := by omega

theorem input (h : Admissible P C) (a : ℕ) (hm : 3<m) (o : Odd m) (g : Model (θ s) T)
    (t : ℤ) (e : B P C a + coeff C a * t ≡ 0 [ZMOD RankFactors.A P C (2^a*m)]) :
    let d := (H T (B P C a) (coeff C a)).det
    Odd d ∧ IsCoprime (coeff C a) d ∧ B P C a + coeff C a * t ≡ 0 [ZMOD d] := by
  have abs := absolute h a hm o g
  have oo : Odd (RankFactors.A P C (2^a*m)) := by
    unfold RankFactors.A;exact_mod_cast odd_part h a hm o
  have l := Nat.le_mul_of_pos_left m (by positivity : 0<2^a)
  have cv : IsCoprime (coeff C a) (RankFactors.A P C (2^a*m)) := by
    have w := (ExplicitComparison.cop h (by omega : 1<2^a*m)).symm
    unfold coeff
    split
    · exact w
    · exact w.neg_left.pow_left
  dsimp only
  rcases signed_abs abs with f|f
  · rw [f];exact ⟨oo,cv,e⟩
  · rw [f];exact ⟨oo.neg,cv.neg_right,e.of_dvd (neg_dvd.mpr (dvd_refl _))⟩

theorem ref_sign (hm : 3<m) (o : Odd m) (hj : j ∈ places m) (both : Bool) :
    let r := ((-1:ℤ):ℝ) + slope both * trace m j
    r ≠ 0 ∧ SineUnit.tone r = ref m both j := by
  obtain ⟨a,b⟩ := sides hm o hj
  cases both
  · simp only [RefNorm.slope,Bool.false_eq_true,if_false,Int.cast_one,Int.cast_neg,one_mul,
      SineUnit.tone,PhaseLaw.neg,ref,left]
    rcases a with ⟨l,r⟩|⟨l,r⟩ <;> split_ifs <;> norm_num <;> linarith
  · simp only [RefNorm.slope,if_true,Int.cast_neg,Int.cast_one,neg_one_mul,
      SineUnit.tone,PhaseLaw.neg,ref,other]
    rcases b with ⟨l,r⟩|⟨l,r⟩ <;> split_ifs <;> norm_num <;> linarith

end FirstPrimes.LucasNorm
