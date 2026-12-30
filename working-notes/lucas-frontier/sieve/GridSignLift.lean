import GridPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Transporting signed reciprocal witnesses along exponent classes.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.GridPeriod
variable {a H H' q k x c v : ℤ}

/-- The strict signed interval becomes a half-open interval for the quotient. -/
theorem quotientInterval (ha : 0<a) (hh : 3≤H) (he : a*x=1+k*H) :
    (-q*H < 2*x ∧ 2*x < q*H) ↔ (-a*q≤2*k ∧ 2*k<a*q) := by
  constructor
  · rintro ⟨left,right⟩
    constructor
    · by_contra! fail
      have h := mul_le_mul_of_nonneg_right (show 2*k+1≤ -a*q by omega) (show 0≤H by omega)
      have e := mul_lt_mul_of_pos_left left ha
      linarith
    · by_contra! fail
      have h := mul_le_mul_of_nonneg_right fail (show 0≤H by omega)
      have e := mul_lt_mul_of_pos_left right ha
      linarith
  · rintro ⟨left,right⟩
    constructor
    · have h := mul_le_mul_of_nonneg_right left (show 0≤H by omega)
      by_contra! fail
      have e := mul_le_mul_of_nonneg_left fail ha.le
      linarith
    · have h := mul_le_mul_of_nonneg_right (show 2*k+1≤a*q by omega) (show 0≤H by omega)
      by_contra! fail
      have e := mul_le_mul_of_nonneg_left fail ha.le
      linarith

def signedInv (a q c v H x : ℤ) : Prop :=
  (-q*H < 2*x ∧ 2*x < q*H) ∧ q*H ∣ (a+c*v*H)*x-1

theorem signedCriterion (ha : 0<a) (hh : 3≤H) :
    signedInv a q c v H x ↔
    ∃ k : ℤ, a*x=1+k*H ∧ (-a*q≤2*k ∧ 2*k<a*q) ∧ q ∣ k+c*v*x := by
  constructor
  · rintro ⟨le,t,e⟩
    have eq : a*x=1+(q*t-c*v*x)*H := by linarith
    exact ⟨_,eq,(quotientInterval ha hh eq).mp le,t,by ring⟩
  · rintro ⟨k,e,b,t,eq⟩
    refine ⟨(quotientInterval ha hh e).mpr b,t,?_⟩
    linear_combination e + H*eq

theorem signedLift (ha : 0<a) (hh : 3≤H) (hh' : 3≤H') (same : 2*a*q ∣ H'-H)
    (inv : signedInv a q c v H x) :
    ∃ y, signedInv a q c v H' y ∧ 2*q ∣ y-x := by
  obtain ⟨t,ht⟩ := same
  obtain ⟨k,e,le,d,eq⟩ := (signedCriterion ha hh).mp inv
  refine ⟨x+2*k*q*t,(signedCriterion ha hh').mpr ?_,k*t,by ring⟩
  refine ⟨k,?_,le,d+2*c*v*k*t,?_⟩
  · linear_combination e - k*ht
  · linear_combination eq

def bitAt (a q c v H b : ℤ) : Prop :=
  ∃ x, signedInv a q c v H x ∧ x%2 = b

theorem bitPeriod (ha : 0<a) (hh : 3≤H) (hh' : 3≤H') (same : 2*a*q ∣ H'-H)
    (b : ℤ) : bitAt a q c v H b ↔ bitAt a q c v H' b := by
  have go (d e : ℤ) (hd : 3≤d) (he : 3≤e) (de : 2*a*q ∣ e-d) :
      bitAt a q c v d b → bitAt a q c v e b := by
    rintro ⟨x,hx,par⟩
    obtain ⟨y,hy,_,eq⟩ := signedLift ha hd he de hx
    refine ⟨y,hy,?_⟩
    have dv : 2 ∣ y-x := ⟨_,eq.trans (mul_assoc _ _ _)⟩
    have := Int.dvd_iff_emod_eq_zero.mp dv
    omega
  exact ⟨go _ _ hh hh' same,go _ _ hh' hh (by rw [← neg_sub];exact dvd_neg.mpr same)⟩

theorem exponentBit {a q X Y h : ℕ} (ha : 0<a) (hx : 3≤h*X) (hy : 3≤h*Y)
    (eq : X ≡ Y [MOD 2*a*q]) (c v b : ℤ) :
    bitAt a q c v (↑(h*X)) b ↔ bitAt a q c v (↑(h*Y)) b := by
  exact bitPeriod (by exact_mod_cast ha) (by exact_mod_cast hx) (by exact_mod_cast hy)
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using (eq.mul_left h).dvd) b

end FirstPrimes.GridPeriod
