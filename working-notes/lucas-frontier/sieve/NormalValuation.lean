import Mathlib.Algebra.Field.ZMod
import NormalBlock
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Exact valuations at each prime of the exponent denominator
that does not divide the numerator or the linear coefficient. -/
namespace FirstPrimes.Normal
open PowerSeries Finset
noncomputable section

def factorialRatio (s i : ℕ) : ℚ := ((s+i).factorial:ℚ) / i.factorial

variable {r : ℕ} [Fact r.Prime]

theorem val_product {α : Type*} (S : Finset α) (g : α → ℚ) (h : ∀ i, g i ≠ 0) :
    padicValRat r (∏ i ∈ S, g i) = ∑ i ∈ S, padicValRat r (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,padicValRat.mul (h _)
      (prod_ne_zero_iff.mpr (fun j _ => h j)),ih]

theorem val_factor (q s i : ℕ) (hq : 0 < q) :
    padicValRat r (D q (s+i) : ℚ) - padicValRat r (D q i : ℚ) =
      s * padicValRat r (q:ℚ) + padicValRat r (factorialRatio s i) := by
  have nz : (q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have fac (n : ℕ) : (n.factorial:ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have d (n : ℕ) : padicValRat r (D q n : ℚ) =
      n * padicValRat r (q:ℚ) + padicValRat r (n.factorial:ℚ) := by
    rw [D,Nat.cast_mul,Nat.cast_pow,padicValRat.mul (pow_ne_zero n nz) (fac n),
        padicValRat.pow nz]
  rw [d,d,factorialRatio,padicValRat.div (fac _) (fac _),Nat.cast_add]
  ring

/-- The fraction p/q need not be in lowest terms.
The prime r may occur to arbitrary exponent in q. -/
theorem exact_valuation (F : Integral) (f : Series) (p q : ℕ)
    (hu : coeff 0 F = 1) (h0 : coeff 0 f = 1) (he : f^q=(liftSeries F)^p)
    (hq : 0 < q) (hd : r ∣ q) (hc : ¬(r:ℤ) ∣ (p:ℤ)*coeff 1 F) (s k : ℕ) :
    (block f s k).det ≠ 0 ∧
    padicValRat r (block f s k).det =
      -((s:ℤ)*k*padicValRat r (q:ℚ)) -
        ∑ i : Fin k, padicValRat r (factorialRatio s i) := by
  obtain ⟨z,e,u⟩ := block_congruence hu h0 he s k
  have unit : ¬ (r:ℤ) ∣ z := by
    have v := (ZMod.intCast_eq_intCast_iff _ _ r).mpr
      (u.of_dvd (show (r:ℤ) ∣ (q:ℤ) by exact_mod_cast hd))
    rw [Int.cast_pow] at v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,v]
    exact pow_ne_zero _ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
  have hz : (z:ℚ) ≠ 0 := Int.cast_eq_zero.not.mpr
    (by intro h;apply unit;rw [h];exact dvd_zero _)
  have vz : padicValRat r (z:ℚ) = 0 := by
    rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd unit,Nat.cast_zero]
  have d (n : ℕ) : (D q n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (D_pos q n hq).ne'
  have left : (∏ i : Fin k, (D q (s+i):ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => d _)
  have right : (∏ i : Fin k, (D q i:ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => d _)
  have nz : (block f s k).det ≠ 0 := by
    intro h
    rw [h,mul_zero] at e
    exact mul_ne_zero right hz e.symm
  refine ⟨nz,?_⟩
  have val := congrArg (padicValRat r) e
  rw [padicValRat.mul left nz,padicValRat.mul right hz,vz,add_zero,
    val_product _ _ (fun _ => d _), val_product _ _ (fun _ => d _)] at val
  have eq : padicValRat r (block f s k).det =
      -∑ i : Fin k, (padicValRat r (D q (s+i):ℚ) - padicValRat r (D q i:ℚ)) := by
    rw [sum_sub_distrib]
    omega
  rw [eq]
  simp only [val_factor _ _ _ hq,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

/-- The proposed square-root formula, with the same factorial ratios,
including s=0 and the empty matrix. -/
theorem square_valuation (F : Integral) (f : Series)
    (hu : coeff 0 F = 1) (h0 : coeff 0 f = 1)
    (he : f^2=liftSeries F) (odd : Odd (coeff 1 F)) (s k : ℕ) :
    (block f s k).det ≠ 0 ∧ padicValRat 2 (block f s k).det =
      -((s:ℤ)*k) - ∑ i : Fin k, padicValRat 2 (factorialRatio s i) := by
  have hc : ¬((2:ℕ):ℤ) ∣ ((1:ℕ):ℤ)*coeff 1 F := by
    rw [Nat.cast_one,one_mul,Nat.cast_ofNat,← even_iff_two_dvd]
    exact Int.not_even_iff_odd.mpr odd
  have h := exact_valuation F f 1 2 hu h0 (by simpa using he) (by decide)
    (dvd_refl 2) hc s k
  rw [padicValRat.self (by decide : 1 < 2),mul_one] at h
  exact h

end
end FirstPrimes.Normal
#print axioms FirstPrimes.Normal.exact_valuation
#print axioms FirstPrimes.Normal.square_valuation
