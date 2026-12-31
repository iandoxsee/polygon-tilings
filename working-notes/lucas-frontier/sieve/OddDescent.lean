import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
/-! The lower cutoffs must agree on one branch. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.OddDescent

def edge (d k : ℕ) : Prop := d ∣ k ∨ d ∣ k+1 ∨ d ∣ 2*k+1

private theorem forbid {a b t x y : ℕ} (ta : t ∣ a) (tb : t ∣ b)
    (ht : 1 < t) (ax : a ∣ x) (by' : b ∣ y)
    (diff : y = x+1 ∨ x = y+1 ∨ y = 2*x+1 ∨ 2*x = y+1) : False := by
  have u := ta.trans ax
  have v := tb.trans by'
  have w := dvd_mul_of_dvd_right u 2
  have ne : ¬ t ∣ 1 := by simpa using (show t ≠ 1 by omega)
  rcases diff with e|e|e|e
  · exact ne ((Nat.dvd_add_right u).mp (e ▸ v : t ∣ x+1))
  · exact ne ((Nat.dvd_add_right v).mp (e ▸ u : t ∣ y+1))
  · exact ne ((Nat.dvd_add_right w).mp (e ▸ v : t ∣ 2*x+1))
  · exact ne ((Nat.dvd_add_right v).mp (e ▸ w : t ∣ y+1))

theorem combine {a b t k : ℕ} (ht : 1 < t) (cop : a.Coprime b)
    (u : edge (a*t) k) (v : edge (b*t) k) : edge (a*b*t) k := by
  have join : ∀ x : ℕ, a*t ∣ x → b*t ∣ x → a*b*t ∣ x := by
    intro x h1 h2
    obtain ⟨w,rfl⟩ := (dvd_mul_left t a).trans h1
    rw [Nat.mul_comm a t] at h1
    rw [Nat.mul_comm b t] at h2
    rw [Nat.mul_comm (a*b) t]
    have h : 0 < t := by omega
    exact mul_dvd_mul_left _ (cop.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mul_dvd_mul_left h h1) (Nat.dvd_of_mul_dvd_mul_left h h2))
  unfold edge at *
  rcases u with u|u|u <;> rcases v with v|v|v
  · exact Or.inl (join _ u v)
  · exact (forbid (dvd_mul_left t a) (dvd_mul_left t b) ht u v (by omega)).elim
  · exact (forbid (dvd_mul_left t a) (dvd_mul_left t b) ht u v (by omega)).elim
  · exact (forbid (dvd_mul_left t a) (dvd_mul_left t b) ht u v (by omega)).elim
  · exact Or.inr (Or.inl (join _ u v))
  · exact (forbid (dvd_mul_left t a) (dvd_mul_left t b) ht u v (by omega)).elim
  · exact (forbid (dvd_mul_left t b) (dvd_mul_left t a) ht v u (by omega)).elim
  · exact (forbid (dvd_mul_left t b) (dvd_mul_left t a) ht v u (by omega)).elim
  · exact Or.inr (Or.inr (join _ u v))

theorem endpoint {a b t k : ℕ} (ht : 1 < t) (cop : a.Coprime b)
    (u : edge (a*t) k) (v : edge (b*t) k) (bound : 2*k < a*b*t) :
    k = 0 ∨ 2*k+1 = a*b*t := by
  rcases combine ht cop u v with h|h|h
  · by_cases z : k = 0
    · exact Or.inl z
    have := Nat.le_of_dvd (by omega) h
    omega
  · have := Nat.le_of_dvd (by omega) h
    omega
  · have := Nat.le_of_dvd (by omega) h
    omega

#print axioms endpoint
end FirstPrimes.OddDescent
