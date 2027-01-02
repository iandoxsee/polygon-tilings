import PowerDescent
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Granville.RationalTriple
open LayerPrimitive LucasContact

variable {P Q : ℤ}

private lemma trace_formula {F : Type} [Field F] (a b : F)
    (s : (P:F) = a+b) (p : (Q:F) = a*b) (t : ℕ) :
    (V P Q t:F) = a^t + b^t := by
  match t with
  | 0 => norm_num [V]
  | 1 => simpa [V] using s
  | j+2 =>
    rw [V, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      trace_formula a b s p (j+1), trace_formula a b s p j, s, p]
    simp only [pow_succ]
    ring

private lemma normI (x : ℤ) : ‖(x:ℂ)‖ = (x.natAbs:ℝ) := by
  rw [Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]

private lemma lowerI (x : ℤ) (h : x ≠ 0) : 1 ≤ (x.natAbs:ℝ) := by
  exact_mod_cast Int.natAbs_pos.mpr h

private lemma joint (x y : ℂ) (r : ℝ) (hs : ‖x+y‖^2 ≤ r) (hd : ‖x-y‖^2 ≤ r) :
    ‖x‖^2 ≤ r ∧ ‖y‖^2 ≤ r := by
  have two : ‖(2:ℂ)‖ = 2 := by simp
  have ha := norm_add_le (x+y) (x-y)
  have hb := norm_sub_le (x+y) (x-y)
  rw [show x+y+(x-y) = 2*x by ring,norm_mul,two] at ha
  rw [show x+y-(x-y) = 2*y by ring,norm_mul,two] at hb
  have bound (a : ℂ) (h : 2*‖a‖ ≤ ‖x+y‖ + ‖x-y‖) : ‖a‖^2 ≤ r := by
    have u := pow_le_pow_left₀ (show 0 ≤ 2*‖a‖ by positivity) h 2
    nlinarith [sq_nonneg (‖x+y‖ - ‖x-y‖)]
  exact ⟨bound x ha,bound y hb⟩

/-- Simultaneous archimedean control from the two integral Lucas coordinates. -/
theorem arch {P Q : ℤ} {n : ℕ} (hp : Admissible P Q) (_hn : 30 < n) :
    ∃ (a b : ℂ) (H : ℝ), (P:ℂ)=a+b ∧ (Q:ℂ)=a*b ∧ 1 ≤ H ∧ ‖a‖ ≤ H ∧ ‖b‖ ≤ H ∧
    (P.natAbs : ℝ) ≤ 2*H ∧ (Q.natAbs : ℝ) ≤ H^2 ∧
    ((P^2-4*Q).natAbs : ℝ) ≤ 4*H^2 ∧ ((V P Q n).natAbs : ℝ) ≤ 2*H^n ∧
    ((U P Q n).natAbs : ℝ) ≤ 2*H^n ∧
    ∀ c : ℕ, (V P Q n).natAbs^2 ≤ 4*c →
      (P^2-4*Q).natAbs*(U P Q n).natAbs^2 ≤ 4*c → H^(2*n) ≤ 4*(c : ℝ) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((P:ℂ)^2-4*Q) (by decide : 0 < 2)
  let a := ((P:ℂ)+z)/2
  let b := ((P:ℂ)-z)/2
  have s : (P:ℂ) = a+b := by unfold a b; ring
  have p : (Q:ℂ) = a*b := by
    unfold a b
    rw [div_mul_div_comm, eq_div_iff (by norm_num : (2:ℂ)*2 ≠ 0)]
    linear_combination hz
  have disc : ((P^2-4*Q:ℤ):ℂ) = (a-b)^2 := by push_cast; rw [s,p]; ring
  have v := trace_formula a b s p n
  have u : (a-b) * (U P Q n:ℂ) = a^n-b^n := LucasContact.binet a b s p n
  let H := max ‖a‖ ‖b‖
  have ha : ‖a‖ ≤ H := le_max_left _ _
  have hb : ‖b‖ ≤ H := le_max_right _ _
  have H0 : 0 ≤ H := (norm_nonneg a).trans ha
  have boundQ : (Q.natAbs : ℝ) ≤ H^2 := by
    rw [← normI,p,norm_mul,sq]
    exact mul_le_mul ha hb (norm_nonneg _) H0
  have H1 : 1 ≤ H := by
    apply (sq_le_sq₀ zero_le_one H0).mp
    rw [one_pow]
    exact (lowerI Q hp.2.1).trans boundQ
  have D : ((P^2-4*Q).natAbs : ℝ) = ‖a-b‖^2 := by rw [← normI,disc,norm_pow]
  have D1 : 1 ≤ ‖a-b‖ := by
    apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
    rw [one_pow,← D]
    exact lowerI _ hp.2.2.2.1
  have ub : ‖a^n‖ + ‖b^n‖ ≤ 2*H^n := by
    rw [norm_pow,norm_pow,two_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha _) (pow_le_pow_left₀ (norm_nonneg _) hb _)
  refine ⟨a,b,H,s,p,H1,ha,hb,?_,boundQ,?_,?_,?_,?_⟩
  · rw [← normI,s,two_mul]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  · rw [D]
    have h := (norm_sub_le a b).trans (add_le_add ha hb)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  · rw [← normI,v]
    exact (norm_add_le _ _).trans ub
  · rw [← normI]
    calc
      _ ≤ ‖a-b‖ * ‖(U P Q n:ℂ)‖ := le_mul_of_one_le_left (norm_nonneg _) D1
      _ = ‖a^n-b^n‖ := by rw [← norm_mul,u]
      _ ≤ _ := (norm_sub_le _ _).trans ub
  · intro c cv cu
    have hs : ‖a^n+b^n‖^2 ≤ 4*(c:ℝ) := by
      rw [← v,normI]
      exact_mod_cast cv
    have hd : ‖a^n-b^n‖^2 ≤ 4*(c:ℝ) := by
      rw [← u,norm_mul,mul_pow,← D,normI]
      exact_mod_cast cu
    have j := joint _ _ _ hs hd
    rw [Nat.mul_comm 2 n,pow_mul]
    rw [norm_pow,norm_pow] at j
    rcases le_total ‖a‖ ‖b‖ with l|l
    · simpa only [H,max_eq_right l] using j.2
    · simpa only [H,max_eq_left l] using j.1

#print axioms arch
end Granville.RationalTriple
