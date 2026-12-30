import FirstPrimes.QuarterObstruction

/-! No wraparound in a short translated interval of unit pairs. -/
namespace NoWrap
open Finset
variable {s m B X D x : ℕ}

def hit (m B X s x : ℕ) : Prop :=
    ∃ y : ℕ, 0 < y ∧ y ≤ X ∧ y.Coprime B ∧
      (s*x ≡ y [MOD m] ∨ m ∣ s*x + y)

theorem criterion (bound : s*D + X < m) (hs : 0 < s) (hc : s.Coprime B)
    (hx : 0 < x) (hd : x ≤ D) (hu : x.Coprime B) :
    hit m B X s x ↔ x ≤ X / s := by
  rw [Nat.le_div_iff_mul_le hs, Nat.mul_comm x s]
  have le := Nat.mul_le_mul_left s hd
  constructor
  · rintro ⟨y, hy, hy', _, eq|div⟩
    · exact (eq.eq_of_lt_of_lt (by omega) (by omega)).le.trans hy'
    · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) div).elim
  · intro ok
    exact ⟨s*x, Nat.mul_pos hs hx, ok, hc.mul_left hu, Or.inl (Nat.ModEq.refl _)⟩

open scoped Classical in
theorem exact_list (bound : s*D + X < m) (hs : 0 < s) (hc : s.Coprime B)
    (A : Finset ℕ) (good : ∀ x ∈ A, 0 < x ∧ x ≤ D ∧ x.Coprime B) :
    A.filter (hit m B X s) = A.filter (fun x => x ≤ X / s) := by
  apply Finset.filter_congr
  intro x hx
  obtain ⟨h1,h2,h3⟩ := good x hx
  exact criterion bound hs hc h1 h2 h3

#print axioms exact_list
end NoWrap
