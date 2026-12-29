import FourBridge

namespace FirstPrimes.FourNeighbors
open FirstPrimes.Lucas

theorem negate_first (P C : ℤ) (n : ℕ) :
    U (-P) C n = (-1:ℤ)^(n+1) * U P C n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => norm_num [U]
  | more i hi hi' =>
    rw [U.eq_3,U.eq_3 P C i,hi,hi',pow_succ _ (i+2),pow_succ _ (i+1)]
    ring

theorem dvd_negate_first (P C a : ℤ) (n : ℕ) : a ∣ U (-P) C n ↔ a ∣ U P C n := by
  rw [negate_first]
  constructor
  · intro h
    have he := dvd_mul_of_dvd_left h ((-1:ℤ)^(n+1))
    rwa [mul_right_comm,←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul] at he
  exact fun h => dvd_mul_of_dvd_right h _

theorem odd_negate_first (P C : ℤ) (n l : ℕ) : OddAt (-P) C l n ↔ OddAt P C l n := by
  simp only [OddAt,PrimitiveAt,neg_sq,dvd_negate_first]

theorem stride_two_positive {P Q : ℤ} {m : ℕ} (hm : 0 < m)
    (hcop : IsCoprime P (-Q)) (hQ : Q%4 = 2)
    (base : ∀ p t : ℤ, 0 < p → IsCoprime p (-t) → t%8 = 4 →
      ∃ l : ℕ, OddAt p (-t) l (2*m)) :
    ∃ l : ℕ, OddAt P (-Q) l (4*m) := by
  apply stride_two hm hcop hQ
  intro p t hc ht
  rcases lt_trichotomy p 0 with hp|hp|hp
  · obtain ⟨l,hl⟩ := base (-p) t (by omega) hc.neg_left ht
    exact ⟨l,(odd_negate_first _ _ _ _).mp hl⟩
  · subst p
    obtain ⟨x,y,he⟩ := hc
    have h₂ : (2:ℤ) ∣ -t := by omega
    have hf : (2:ℤ) ∣ 1 := by
      rw [←he,mul_zero,zero_add]
      exact dvd_mul_of_dvd_right h₂ y
    exact (by omega : False).elim
  exact base p t hp hc ht

#print axioms odd_negate_first
#print axioms stride_two_positive

end FirstPrimes.FourNeighbors
