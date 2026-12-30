import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Tactic.Ring

/-! Gluing two short congruence intervals over overlapping moduli.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
variable {N p r m : ℕ} {T i j : ℤ}

/-- Overlap fixes the actual signed representatives before coprimality is used. -/
theorem glueShort (hc : p.Coprime r) (sep : (i-j).natAbs < m)
    (hi : (↑(m*r) : ℤ) ∣ T-i) (hj : (↑(m*p) : ℤ) ∣ T-j) :
    i=j ∧ (↑(m*(p*r)) : ℤ) ∣ T-i := by
  have ai : (m:ℤ) ∣ T-i := (Int.ofNat_dvd.mpr (dvd_mul_right _ _)).trans hi
  have aj : (m:ℤ) ∣ T-j := (Int.ofNat_dvd.mpr (dvd_mul_right _ _)).trans hj
  have he : (m:ℤ) ∣ i-j := by
    rw [show i-j = T-j-(T-i) by ring]
    exact dvd_sub aj ai
  have eq : i=j := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he
    (by simpa only [Int.natAbs_natCast] using sep))
  subst j
  refine ⟨rfl, Int.natCast_dvd.mpr ?_⟩
  obtain ⟨c,hc'⟩ := Int.natCast_dvd.mp ai
  have hr := Int.natCast_dvd.mp hi
  have hp := Int.natCast_dvd.mp hj
  rw [hc'] at hr hp ⊢
  have hm : 0 < m := by omega
  rw [Nat.mul_dvd_mul_iff_left hm] at hr hp ⊢
  exact hc.mul_dvd_of_dvd_of_dvd hp hr

/-- Membership in the three congruence classes -1, 0, 1. -/
def NearZero (T : ℤ) (n : ℕ) : Prop :=
  ∃ i : ℤ, -1 ≤ i ∧ i ≤ 1 ∧ (n:ℤ) ∣ T-i

/-- Two distinct repeated prime factors suffice. No parity hypothesis on N. -/
theorem threeResidueGlue (hn : 0 < N) (hp : p.Prime) (hr : r.Prime)
    (ne : p ≠ r) (sp : p^2 ∣ N) (sr : r^2 ∣ N)
    (a : NearZero T (N/p)) (b : NearZero T (N/r)) : NearZero T N := by
  have hc := (Nat.coprime_primes hp hr).mpr ne
  obtain ⟨k,hk⟩ := (hc.pow 2 2).mul_dvd_of_dvd_of_dvd sp sr
  let m := p*r*k
  have e : N = m*(p*r) := by rw [hk]; unfold m; ring
  have hm : 0 < m := by
    by_contra! h
    rw [e, Nat.eq_zero_of_le_zero h, zero_mul] at hn
    omega
  have h4 : 4 ≤ m := (Nat.mul_le_mul hp.two_le hr.two_le).trans
    (Nat.le_of_dvd hm (dvd_mul_right (p*r) k))
  have ep : N/p = m*r := by
    rw [e, show m*(p*r) = p*(m*r) by ring, Nat.mul_div_cancel_left _ hp.pos]
  have er : N/r = m*p := by
    rw [e, show m*(p*r) = r*(m*p) by ring, Nat.mul_div_cancel_left _ hr.pos]
  rw [ep] at a
  rw [er] at b
  obtain ⟨i,ia,ib,hi⟩ := a
  obtain ⟨j,ja,jb,hj⟩ := b
  rw [e]
  exact ⟨i,ia,ib,(glueShort hc (by omega) hi hj).2⟩

end FirstPrimes.Spacing
