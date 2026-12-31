import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

/-! Isolation at the first divisor above a short cutoff.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.DivisorWindow

def hit (q j d b : ℕ) : Prop :=
  ∃ y : ℕ, 1 ≤ y ∧ y ≤ j ∧ (d ≡ b*y [MOD q] ∨ q ∣ d + b*y)

theorem isolate {A B q j d b : ℕ} (ha : j < A) (hb : 0 < B)
    (small : 2*(A*B) < q) (ab : A.Coprime B)
    (first : ∀ u : ℕ, u ∣ A*B → j < u → A ≤ u)
    (hd : d ∣ A) (hbb : b ∣ B) :
    hit q j d b ↔ b = 1 ∧ d ≠ A := by
  have pa : 0 < A := by omega
  have pd : 0 < d := Nat.pos_of_dvd_of_pos hd pa
  have pb : 0 < b := Nat.pos_of_dvd_of_pos hbb hb
  have da := Nat.le_of_dvd pa hd
  have dl : d ≤ A*B := da.trans (Nat.le_mul_of_pos_right A hb)
  have cd : b.Coprime d := (ab.symm.of_dvd_left hbb).of_dvd_right hd
  constructor
  · rintro ⟨y, _, hy, h⟩
    have byle : b*y ≤ A*B := by
      rw [Nat.mul_comm b]
      exact Nat.mul_le_mul (by omega) (Nat.le_of_dvd hb hbb)
    have e : d = b*y := by
      rcases h with pos | neg
      · unfold Nat.ModEq at pos
        rwa [Nat.mod_eq_of_lt (show d < q by omega),
          Nat.mod_eq_of_lt (show b*y < q by omega)] at pos
      · have := Nat.le_of_dvd (by omega) neg
        omega
    have one : b = 1 := by
      have dv : b ∣ d := e.symm ▸ dvd_mul_right b y
      exact Nat.eq_one_of_dvd_one (cd.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl b) dv)
    rw [one,one_mul] at e
    exact ⟨one,by omega⟩
  · rintro ⟨rfl,ne⟩
    have h : d ≤ j := by
      by_contra! hi
      exact ne (le_antisymm da (first _ (hd.trans (dvd_mul_right A B)) hi))
    exact ⟨d,pd,h,Or.inl (by rw [one_mul])⟩

#print axioms isolate
end FirstPrimes.DivisorWindow
