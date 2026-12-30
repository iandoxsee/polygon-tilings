import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace FirstPrimes.ProjectedQuarters
variable {G : Type*} [AddCommGroup G]

-- F k a means the order at zero of a is at least k.
-- E(i,e), O(i,e) are at step e*4^i. A only lists divisors e>1.
theorem impossible
    (F : ℤ → G → Prop) (zero : ∀ k, F k 0)
    (add : ∀ k a b, F k a → F k b → F k (a+b))
    (sub : ∀ k a b, F k a → F k b → F k (a-b))
    (mono : ∀ i j a, i ≤ j → F j a → F i a)
    (E O : ℕ → ℤ → G) (A : Finset ℤ) (bit : ℤ → Bool)
    (large : ∀ e ∈ A, 3 ≤ e)
    (project : ∀ i, E i 1 = ∑ e ∈ A, if bit e then E i e else O i e)
    (odd : ∀ i e, (e = 1 ∨ e ∈ A) → F (e*4^i) (O i e) ∧ ¬ F (e*4^i+1) (O i e))
    (step : ∀ i e k, (e = 1 ∨ e ∈ A) → (F (k+2*(e*4^i)) (E (i+1) e) ↔ F k (E i e + O i e)))
    (C : ℕ) (base : ∀ e ∈ A, F (e-C) (E 0 e)) : False := by
  have grow (i : ℕ) : (i : ℤ) < 4^i := by
    induction i with
    | zero => rw [pow_zero,Int.natCast_zero];omega
    | succ j ih => rw [pow_succ, Int.natCast_succ]; omega
  have bound (i : ℕ) (e : ℤ) (he : e ∈ A) :
      ∀ k : ℤ, 3*k ≤ 2*(e*4^i)-3*C → F k (E i e) := by
    have ep := large e he
    induction i with
    | zero =>
      intro k hk
      rw [pow_zero,mul_one] at hk
      exact mono _ _ _ (by omega) (base _ he)
    | succ j ih =>
      intro k hk
      rw [pow_succ, ← mul_assoc e] at hk
      have eq := step j e (k-2*(e*4^j)) (Or.inr he)
      rw [sub_add_cancel] at eq
      apply eq.mpr
      apply add
      · exact ih _ (by omega)
      · have p := Int.mul_nonneg (show 0 ≤ e by omega) (show 0 ≤ (4:ℤ)^j by have := grow j;omega)
        exact mono _ _ _ (by omega) (odd j e (Or.inr he)).1
  have strong (i : ℕ) : F (2*4^i-C) (E i 1) := by
    rw [project]
    have sum (s : Finset ℤ) : s ⊆ A →
        F (2*4^i-C) (∑ e ∈ s, if bit e then E i e else O i e) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact fun _ => zero _
      | @insert e s he ih =>
        intro incl
        have ea := incl (Finset.mem_insert_self e s)
        have ep := large e ea
        have mul := Int.mul_le_mul_of_nonneg_right ep (show 0 ≤ (4:ℤ)^i by have := grow i; omega)
        rw [Finset.sum_insert he]
        apply add
        · split
          · exact bound i e ea _ (by omega)
          · have := grow i
            exact mono _ _ _ (by omega) (odd i e (Or.inr ea)).1
        · exact ih (fun _ h => incl (Finset.mem_insert_of_mem h))
    exact sum A (fun _ h => h)
  have := grow C
  have eq := step C 1 ((4:ℤ)^C+1) (Or.inl rfl)
  rw [one_mul] at eq
  have next := strong (C+1)
  rw [pow_succ] at next
  have z := eq.mp (mono _ _ _ (by omega) next)
  have r := sub _ _ _ z (mono _ _ _ (by omega) (strong C))
  rw [add_sub_cancel_left] at r
  have ne := (odd C 1 (Or.inl rfl)).2
  rw [one_mul] at ne
  exact ne r

#print axioms impossible
end FirstPrimes.ProjectedQuarters
