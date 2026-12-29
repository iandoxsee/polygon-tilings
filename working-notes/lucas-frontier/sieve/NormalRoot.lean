import Mathlib.Tactic.LinearCombination
import NormalDenominator

/-! Existence and uniqueness of the normalized rational q-th root
by solving the coefficient equations one degree at a time. -/
namespace FirstPrimes.Normal
open PowerSeries Finset
noncomputable section

theorem pow_agree (f g : Series) (n : ℕ) (h : ∀ i ≤ n, coeff i f = coeff i g) (d : ℕ) :
    ∀ i ≤ n, coeff i (f^d) = coeff i (g^d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    intro i hi
    rw [pow_succ,pow_succ,coeff_mul,coeff_mul]
    apply sum_congr rfl
    intro j hj
    rw [mem_antidiagonal] at hj
    rw [ih _ (by omega),h _ (by omega)]

theorem power_change (f g : Series) (h0 : coeff 0 f=1) (n : ℕ)
    (h : ∀ i ≤ n, coeff i f = coeff i g) (d : ℕ) :
    coeff (n+1) (f^d) - coeff (n+1) (g^d) = d * (coeff (n+1) f - coeff (n+1) g) := by
  have g0 : coeff 0 g=1 := by rw [← h _ (Nat.zero_le _),h0]
  induction d with
  | zero => simp
  | succ d ih =>
    have eq : (∑ i ∈ range n, coeff (i+1) (f^d)*coeff (n-i) f) =
        ∑ i ∈ range n, coeff (i+1) (g^d)*coeff (n-i) g := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [pow_agree _ _ _ h d (i+1) hi,h (n-i) (by omega)]
    rw [split_power f h0,split_power g g0,eq,Nat.cast_succ]
    linear_combination ih

def rootCoeff (q : ℕ) (H : Series) : ℕ → ℚ
  | 0 => 1
  | n+1 =>
    let g : Series := PowerSeries.mk (fun j => if _ : j ≤ n then rootCoeff q H j else 0)
    (coeff (n+1) H - coeff (n+1) (g^q)) / (q:ℚ)
termination_by i => i

def root (q : ℕ) (H : Series) : Series := PowerSeries.mk (rootCoeff q H)

theorem root_zero (q : ℕ) (H : Series) : coeff 0 (root q H) = 1 := by
  rw [root,coeff_mk,rootCoeff]

theorem root_pow (q : ℕ) (hq : 0 < q) (H : Series) (hH : coeff 0 H=1) :
    (root q H)^q = H := by
  ext i
  cases i with
  | zero =>
    rw [hH,coeff_zero_eq_constantCoeff,map_pow,← coeff_zero_eq_constantCoeff,root_zero,one_pow]
  | succ n =>
    let g : Series := PowerSeries.mk (fun j => if j ≤ n then rootCoeff q H j else 0)
    have h (i : ℕ) (hi : i ≤ n) : coeff i (root q H) = coeff i g := by
      unfold g
      rw [root,coeff_mk,coeff_mk,if_pos hi]
    have e := power_change _ _ (root_zero q H) n h q
    have hg : coeff (n+1) g = 0 := by simp [g,coeff_mk]
    have hf : coeff (n+1) (root q H) =
        (coeff (n+1) H - coeff (n+1) (g^q))/(q:ℚ) := by
      rw [root,coeff_mk,rootCoeff]
      simp only [g,dite_eq_ite]
    rw [hg,sub_zero,hf,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne')] at e
    linear_combination e

theorem root_unique (q : ℕ) (hq : 0 < q) (H f : Series) (hH : coeff 0 H=1)
    (h0 : coeff 0 f=1) (he : f^q = H) : f = root q H := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [h0,root_zero]
    | succ n =>
      have h (i : ℕ) (hi : i ≤ n) : coeff i f = coeff i (root q H) := ih i (by omega)
      have e := power_change _ _ h0 n h q
      rw [he,root_pow _ hq _ hH,sub_self] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left
        (Nat.cast_ne_zero.mpr hq.ne'))

def rationalPower (F : Integral) (p q : ℕ) := root q (liftSeries F ^ p)

theorem rationalPower_pow (F : Integral) (p q : ℕ) (hu : coeff 0 F = 1) (hq : 0 < q) :
    (rationalPower F p q)^q = (liftSeries F)^p := by
  apply root_pow q hq
  rw [coeff_zero_eq_constantCoeff,map_pow,← coeff_zero_eq_constantCoeff,lift_coeff,hu,
      Int.cast_one,one_pow]

end
end FirstPrimes.Normal
#print axioms FirstPrimes.Normal.root_pow
#print axioms FirstPrimes.Normal.root_unique
#print axioms FirstPrimes.Normal.rationalPower_pow
