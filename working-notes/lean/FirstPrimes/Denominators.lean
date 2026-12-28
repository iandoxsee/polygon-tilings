import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! A shared obstruction for the Pell and Fibonacci rational series arguments. -/
namespace FirstPrimes.Series

open PowerSeries
noncomputable section

theorem odd_coeff_sq (a : PowerSeries (ZMod 2)) (k : ℕ) :
    coeff (2*k+1) (a^2) = 0 := by
  rw [sq, coeff_mul]
  apply Finset.sum_involution (fun p _ => p.swap)
  · intro p _
    exact (show ∀ x y : ZMod 2, x*y + y*x = 0 by decide) _ _
  · intro p hp _ he
    have hsum := Finset.mem_antidiagonal.mp hp
    have e := congrArg Prod.fst he
    change p.2 = p.1 at e
    omega
  · intro p _
    rfl
  · intro p hp
    rw [Finset.mem_antidiagonal] at *
    exact (add_comm p.2 p.1).trans hp

local instance : NoZeroDivisors (ZMod 2) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by decide

abbrev red := PowerSeries.map (Int.castRingHom (ZMod 2))

theorem descend (y : PowerSeries ℤ)
    (stop : ∀ (d : ℕ) (a : PowerSeries ℤ), (d : ZMod 2) = 1 →
      a^2 = (C (d:ℤ))^2 * y → False)
    (d : ℕ) (hd : 0 < d) (a : PowerSeries ℤ) (he : a^2 = (C (d:ℤ))^2 * y) : False := by
  have h := congrArg red he
  simp only [map_pow, map_mul, red, PowerSeries.map_C, Int.coe_castRingHom,
    Int.cast_natCast] at h
  by_cases hz : (d : ZMod 2) = 0
  · rw [hz, map_zero, sq, sq, zero_mul, zero_mul] at h
    have h0 : red a = 0 := mul_self_eq_zero.mp h
    have hev (n : ℕ) : (2:ℤ) ∣ coeff n a := by
      have e := congrArg (coeff n) h0
      rw [red, coeff_map, map_zero, Int.coe_castRingHom,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at e
      exact e
    choose b hb using hev
    have ha : a = C 2 * PowerSeries.mk b := by
      ext n
      rw [coeff_C_mul, coeff_mk]
      exact hb n
    obtain ⟨e, he'⟩ := (ZMod.natCast_eq_zero_iff d 2).mp hz
    rw [ha, he', Nat.cast_mul, Nat.cast_ofNat, map_mul, mul_pow, mul_pow, mul_assoc] at he
    have hn : (C 2 : PowerSeries ℤ) ≠ 0 := by
      intro h'
      have hh := congrArg constantCoeff h'
      rw [constantCoeff_C, map_zero] at hh
      contradiction
    exact descend y stop e (by omega) (PowerSeries.mk b)
      (mul_left_cancel₀ (pow_ne_zero _ hn) he)
  · have ho := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) d hz
    exact stop d a ho he
termination_by d
decreasing_by omega

theorem no_clearing (y : PowerSeries ℤ) (k : ℕ) (hy : ¬ (2:ℤ) ∣ coeff (2*k+1) y)
    (d : ℕ) (hd : 0 < d) (a : PowerSeries ℤ) (he : a^2 = (C (d:ℤ))^2 * y) : False := by
  refine descend y ?_ d hd a he
  intro m b ho eq
  have h := congrArg red eq
  simp only [map_pow, map_mul, red, PowerSeries.map_C, Int.coe_castRingHom,
    Int.cast_natCast, ho, map_one, one_pow, one_mul] at h
  have hh := odd_coeff_sq (red b) k
  unfold red at hh
  rw [h, coeff_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  exact hy hh

def Bounded (w : PowerSeries ℚ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ a : PowerSeries ℤ,
    PowerSeries.map (Int.castRingHom ℚ) a = C (d:ℚ) * w

theorem unbounded (y : PowerSeries ℤ) (k : ℕ) (hy : ¬ (2:ℤ) ∣ coeff (2*k+1) y)
    (w : PowerSeries ℚ) (hw : w^2 = PowerSeries.map (Int.castRingHom ℚ) y) :
    ¬ Bounded w := by
  rintro ⟨d, hd, a, ha⟩
  apply no_clearing y k hy d hd a
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [map_pow, ha, mul_pow, hw, map_mul, map_pow, PowerSeries.map_C,
    Int.coe_castRingHom, Int.cast_natCast]

private theorem leading (u v : PowerSeries ℤ) (n : ℕ)
    (h : ∀ i, i < n → coeff i u = 0) :
    coeff n (u*v) = coeff n u * constantCoeff v := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · exact congrArg (coeff n u * ·) (coeff_zero_eq_constantCoeff_apply v)
  · intro p hp ne
    have eq := Finset.mem_antidiagonal.mp hp
    have lt : p.1 < n := by
      by_contra h'
      exact ne (Prod.ext (by omega) (by omega))
    rw [h _ lt, zero_mul]
  · intro hn
    exact (hn (Finset.mem_antidiagonal.mpr (by simp))).elim

/-- Works at any first positive exponent, even after arbitrary integral rescaling. -/
theorem first_term (y : PowerSeries ℤ) (n : ℕ) (h0 : constantCoeff y = 1)
    (low : ∀ i, i < n → coeff i (y-1) = 0)
    (hy : ¬ (2:ℤ) ∣ coeff n (y-1))
    (w : PowerSeries ℚ) (hw : w^2 = PowerSeries.map (Int.castRingHom ℚ) y) :
    ¬ Bounded w := by
  rintro ⟨d, hd, a, ha⟩
  refine descend y ?stop d hd a ?_
  rotate_left
  · apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [map_pow, ha, mul_pow, hw, map_mul, PowerSeries.map_C,
      Int.coe_castRingHom, Int.cast_natCast]
  intro m b ho eq
  have e0 := congrArg constantCoeff eq
  rw [map_pow, map_mul, map_pow, constantCoeff_C, h0, mul_one] at e0
  have hm : (m : ℤ) ≠ 0 := by
    intro he
    have hz : m = 0 := by omega
    rw [hz, Nat.cast_zero] at ho
    contradiction
  have hh : constantCoeff b ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 2 ≠ 0)] at e0
    exact pow_ne_zero 2 hm e0.symm
  let u := b - C (constantCoeff b)
  let v := b + C (constantCoeff b)
  have hv : constantCoeff v = constantCoeff b + constantCoeff b := by
    unfold v
    rw [map_add, constantCoeff_C]
  have uv : u*v = C ((m : ℤ)^2) * (y-1) := by
    unfold u v
    rw [mul_comm, ← sq_sub_sq, eq, ← map_pow, ← map_pow, e0]
    ring
  have vanish (i : ℕ) (hi : i < n) : coeff i u = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have e := leading u v i (fun j hj => ih j hj (by omega))
      rw [uv, coeff_C_mul, low _ hi, mul_zero, hv] at e
      exact (mul_eq_zero.mp e.symm).resolve_right (by omega)
  have e := leading u v n vanish
  rw [uv, coeff_C_mul, hv, ← two_mul, mul_left_comm] at e
  have hz := congrArg (Int.castRingHom (ZMod 2)) e
  have htwo : (2 : ZMod 2) = 0 := by decide
  simp only [map_mul, map_pow, map_ofNat, Int.coe_castRingHom, Int.cast_natCast, ho,
    one_pow, one_mul, htwo, zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  exact hy hz

/-- The cubic radicand of the adjacent-level modular argument. -/
theorem cube (x : PowerSeries ℤ) (n : ℕ) (h0 : constantCoeff x = 1)
    (low : ∀ i, i < n → coeff i (x-1) = 0)
    (hx : ¬ (2:ℤ) ∣ coeff n (x-1))
    (w : PowerSeries ℚ) (hw : w^2 = (PowerSeries.map (Int.castRingHom ℚ) x)^3) :
    ¬ Bounded w := by
  rw [← map_pow] at hw
  have ident (i : ℕ) (hi : i ≤ n) :
      coeff i (x^3-1) = coeff i (x-1) * 3 := by
    rw [show x^3-1 = (x-1)*(x^2+x+1) by ring,
        leading _ _ i (fun j hj => low j (by omega)),
        map_add, map_one, map_add, map_pow, h0]
    ring
  apply first_term (x^3) n _ _ _ w hw
  · rw [map_pow, h0, one_pow]
  · intro i hi
    rw [ident i hi.le, low i hi, zero_mul]
  · rw [ident n le_rfl]
    omega

end
end FirstPrimes.Series
