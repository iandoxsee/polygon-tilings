import ConjugateRoute

namespace ConjugateRoute

def twos : Nat → Nat
  | 0 => 0
  | i+1 => twos i + if (i+1)%3 = 2 then 1 else 0

theorem twosCount (i : Nat) : twos i = (i+1)/3 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [twos,ih];split <;> omega

def folded (p j : Nat) := min (j%p) (p-(j%p))

theorem doubleMiss (p i : Nat) (r : p%3=1) (hi : 2*i<p) (a : i%3=2) :
    folded p (2*i) % 3 ≠ 2 := by
  unfold folded
  rw [Nat.mod_eq_of_lt hi]; omega

theorem sixHit (p i : Nat) (r : p%3=1) (hi : 2*i<p) :
    folded p (6*i) % 3 = 2 ↔ p<6*i ∧ 6*i<2*p := by
  unfold folded
  by_cases a : 6*i<p
  · rw [Nat.mod_eq_of_lt a]; omega
  rw [Nat.mod_eq_sub_mod (by omega : p ≤ 6*i)]
  by_cases b : 6*i-p<p
  · rw [Nat.mod_eq_of_lt b]; omega
  rw [Nat.mod_eq_sub_mod (by omega : p ≤ 6*i-p),Nat.mod_eq_of_lt (by omega : 6*i-p-p<p)]
  omega

theorem sixOdd (u : Nat) (o : u%2=1) :
    (twos (2*u)-twos u)%2=1 := by
  rw [twosCount,twosCount]
  have h : u = 6*(u/6)+1 ∨ u = 6*(u/6)+3 ∨ u = 6*(u/6)+5 := by omega
  rcases h with h|h|h <;> omega

/-- For p = 6u+1 the intersections at multipliers 2 and 6
    have opposite parity. Only the congruence computation uses Lean. -/
theorem traceSix (u : Nat) (o : u%2=1) :
    (∀ i, 2*i<6*u+1 → i%3=2 → folded (6*u+1) (2*i) % 3 ≠ 2) ∧
    (∀ i, 2*i<6*u+1 → (folded (6*u+1) (6*i) % 3 = 2 ↔ u<i ∧ i≤2*u)) ∧
    (twos (2*u)-twos u)%2=1 := by
  refine ⟨fun i => doubleMiss _ i (by omega),?_,sixOdd u o⟩
  intro i hi
  rw [sixHit _ _ (by omega) hi];omega

#print axioms traceSix
end ConjugateRoute
