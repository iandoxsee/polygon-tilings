import Mathlib.Tactic.Ring
namespace FirstPrimes.OddDescent

theorem descend (F : ℕ → ℕ → Prop) (N : ℕ)
    (swap : ∀ a b, 0 < a → a ≤ N → 0 < b → b ≤ N → a%2 ≠ b%2 →
      (F a b ↔ F b a))
    (fold : ∀ a b c, a ≤ N → 0 < b → b ≤ N → c ≤ N →
      a%2 ≠ b%2 → (c = a - 2*b ∧ 2*b ≤ a ∨ c = 2*b-a ∧ a ≤ 2*b) →
      (F a b ↔ F c b))
    (start : ∀ b, 0 < b → b ≤ N → b%2 = 1 → F 0 b)
    (a b : ℕ) (ha : a ≤ N) (hb : 0 < b) (hbn : b ≤ N)
    (opp : a%2 ≠ b%2) : F a b := by
  by_cases z : a = 0
  · subst a
    exact start b hb hbn (by omega)
  by_cases h : a < b
  · apply (swap _ _ (by omega) ha hb hbn opp).mpr
    exact descend F N swap fold start b a hbn (by omega) ha (Ne.symm opp)
  let c := if 2*b ≤ a then a-2*b else 2*b-a
  have hc : c < a := by unfold c; split <;> omega
  have cp : c%2 = a%2 := by unfold c; split <;> omega
  apply (fold a b c ha hb hbn (by omega) opp (by unfold c; split <;> omega)).mpr
  exact descend F N swap fold start c b (by omega) hb hbn (by omega)
termination_by (a+b,b)
decreasing_by all_goals omega

#print axioms descend
end FirstPrimes.OddDescent

namespace FirstPrimes.OddDescent

-- Distances at a complementary pair of edges on the odd triangle.
theorem complement (a c b A C R H : ℤ) (sum : a+c = b)
    (tie : 2*a ≠ b) (hp : 0 < H)
    (hA : -H < 2*(A-R) - (2*a-b)*H ∧ 2*(A-R) - (2*a-b)*H < H)
    (hC : -H < 2*(C-R) - (2*c-b)*H ∧ 2*(C-R) - (2*c-b)*H < H) :
    (A ≤ R ↔ R < C) := by
  have he : (2*c-b)*H = -((2*a-b)*H) := by rw [show 2*c-b = -(2*a-b) by omega, neg_mul]
  rcases lt_or_gt_of_ne tie with h | h
  · have := Int.mul_le_mul_of_nonneg_right (show 2*a-b ≤ -1 by omega) (show 0 ≤ H by omega)
    rw [neg_one_mul] at this
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 2*a-b by omega) (show 0 ≤ H by omega)
    rw [one_mul] at this
    omega

#print axioms complement
end FirstPrimes.OddDescent

namespace FirstPrimes.OddDescent

-- No hit between odd representatives with multipliers of opposite parity.
theorem nohit (a b x y m X N : ℕ) (ha : a ≤ N) (hb : b ≤ N)
    (hx : x ≤ X) (hy : y ≤ X) (hxo : x%2 = 1) (hyo : y%2 = 1)
    (par : a%2 ≠ b%2) (size : 2*N*X < m) :
    ¬ ((a*x)%m = (b*y)%m ∨ (a*x+b*y)%m = 0) := by
  have h := Nat.mul_le_mul ha hx
  have g := Nat.mul_le_mul hb hy
  rw [Nat.mul_assoc] at size
  have hne : a*x ≠ b*y := by
    intro e
    apply par
    have f : (a*x)%2 = (b*y)%2 := congrArg (fun i => i%2) e
    rw [Nat.mul_mod a, Nat.mul_mod b, hxo, hyo, Nat.mul_one, Nat.mul_one,
        Nat.mod_mod, Nat.mod_mod] at f
    exact f
  rw [Nat.mod_eq_of_lt (show a*x < m by omega),
      Nat.mod_eq_of_lt (show b*y < m by omega),
      Nat.mod_eq_of_lt (show a*x+b*y < m by omega)]
  omega

#print axioms nohit
end FirstPrimes.OddDescent
