import TraceSix
namespace ConjugateRoute

/-- Compare quartets (0,1,k,k+1) in Frobenius exponents. -/
theorem parityPeriod (d : Nat) (h : Nat → Bool)
    (quartets : ∀ k, 2 ≤ k → k+1<d →
      (h k ^^ h (k-1)) = (h (k+1) ^^ h k))
    (i : Nat) (lo : 1≤i) (hi : i+2<d) : h (i+2) = h i := by
  have eq := quartets (i+1) (by omega) hi
  rw [Nat.add_sub_cancel] at eq
  cases a : h i <;> cases b : h (i+1) <;> cases c : h (i+2) <;>
    simp [a,b,c] at eq ⊢

def evenTest (c : Bool) (d : Nat) : Prop :=
  let w := (state c d).1
  let v := (triples w).2.1
  w % 2 = 1 ∧ v = true ∧ (w.testBit 1 = v ∨ (c=true ∧ d%3=0))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem evenBits (c : Bool) (d : Nat) (e : d%4=2) (third : d%3≠1) :
    evenTest c d := by
  by_cases small : d < 96
  · have : d=2 ∨ d=6 ∨ d=14 ∨ d=18 ∨ d=26 ∨ d=30 ∨ d=38 ∨ d=42 ∨ d=50 ∨ d=54 ∨ d=62 ∨ d=66 ∨ d=74 ∨ d=78 ∨ d=86 ∨ d=90 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases c <;>
      (unfold evenTest; dsimp only; decide)
  · obtain ⟨n,rfl⟩ : ∃ n, d=96+n := ⟨d-96, by omega⟩
    have h := evenBits c n (by omega) (by omega)
    unfold evenTest at h ⊢
    rw [period, show (96+n)%3=n%3 by omega]
    exact h
termination_by d

set_option maxHeartbeats 1600000 in
theorem twelveHit (p i : Nat) (r : p%3=1) (hi : 2*i<p) :
    folded p (12*i) % 3 = 2 ↔ (p<12*i ∧ 12*i<2*p) ∨ (4*p<12*i ∧ 12*i<5*p) := by
  unfold folded
  by_cases a0 : 12*i<p
  · rw [Nat.mod_eq_of_lt a0]; omega
  rw [Nat.mod_eq_sub_mod (by omega : p ≤ 12*i)]
  by_cases a1 : 12*i-p<p
  · rw [Nat.mod_eq_of_lt a1]; omega
  rw [Nat.mod_eq_sub_mod (by omega : p ≤ 12*i-p)]
  by_cases a2 : 12*i-p-p<p
  · rw [Nat.mod_eq_of_lt a2]; omega
  rw [Nat.mod_eq_sub_mod (by omega : p ≤ 12*i-p-p)]
  by_cases a3 : 12*i-p-p-p<p
  · rw [Nat.mod_eq_of_lt a3]; omega
  rw [Nat.mod_eq_sub_mod (by omega : p ≤ 12*i-p-p-p)]
  by_cases a4 : 12*i-p-p-p-p<p
  · rw [Nat.mod_eq_of_lt a4]; omega
  rw [Nat.mod_eq_sub_mod (by omega : p ≤ 12*i-p-p-p-p)]
  rw [Nat.mod_eq_of_lt (by omega : 12*i-p-p-p-p-p<p)]
  omega

theorem traceTwelve (v : Nat) :
    (∀ i, 2*i<12*v+1 →
      (folded (12*v+1) (12*i) % 3 = 2 ↔ (v<i ∧ i≤2*v) ∨ (4*v<i ∧ i≤5*v))) ∧
    (twos (2*v)-twos v)+(twos (5*v)-twos (4*v)) =
      2*(twos (2*v)-twos v) := by
  constructor
  · intro i hi
    rw [twelveHit _ _ (by omega) hi]; omega
  · simp only [twosCount]
    have h : v=3*(v/3) ∨ v=3*(v/3)+1 ∨ v=3*(v/3)+2 := by omega
    rcases h with h|h|h <;> omega

#print axioms parityPeriod
#print axioms evenBits
#print axioms traceTwelve
end ConjugateRoute

