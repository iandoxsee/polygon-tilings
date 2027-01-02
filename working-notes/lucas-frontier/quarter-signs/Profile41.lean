import MinimalIndices
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- The analytic comparisons and the number-field calculations are explicit
   external hypotheses. No axiom is added to the library. -/
namespace Granville.Profile41
open LayerPrimitive

/-- The order-two loss is confined to a triangle around contact. -/
theorem clipped (x c e : ℝ) :
    min x (min (c-e) (2*c-x)) =
    min x (2*c-x) - max 0 (e-|x-c|) := by
  rw [abs_eq_max_neg]
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Normalized mixed-order comparison after subtracting the mark height. -/
theorem nonreal {k h J m D : ℝ} (_hk : 30 ≤ k) (hh : 4 ≤ h)
    (s : 0.119 * (k*h) ≤ J/2 + D*h + m + 8 + 11*h/k)
    {b u : ℝ} (inherited : J ≤ b*h + u)
    (budget : m + 8 + u/2 < 4 * (0.119*k - D - b/2 - 11/k))
    (nonneg : 0 ≤ m + 8 + u/2) : False := by
  have c := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ 0.119*k - D - b/2 - 11/k by linarith)
  rw [show 11*h/k = h*(11/k) by ring] at s
  linarith

theorem realRoots {h k phi u L W t : ℝ} (hh : 4 ≤ h)
    (upper : t ≤ u * (0.6761*k*h + 10.15*h + 10.15*5.5))
    (lower : phi*h - W - L ≤ t)
    (budget : u*(10.15*5.5)+W+L < 4*(phi-u*(0.6761*k+10.15)))
    (cost : 0 ≤ u*(10.15*5.5)+W+L) : False := by
  have := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ phi-u*(0.6761*k+10.15) by linarith)
  linarith

/-- The two independent inertia constraints on the commutator. -/
theorem alternating {x y z : Bool} (a : (x ^^ y) = false) (b : z = false) :
    (x,y,z) = (false,false,false) ∨ (x,y,z) = (true,true,false) := by
  revert x y z
  decide

theorem norm85 {K : Type*} [Field K] [CharZero K] (s : K) (hs : s^2 = 21) :
    ((19+s)/2)*((19-s)/2) = 85 := by
  linear_combination -hs/4

def lastTwenty : List ℕ := [1110,1155,1190,1230,1290,1330,1365,1410,1430,1610,
  1785,1995,2145,2310,2415,2730,3570,3990,4290,4830]

def oddBases : List ℕ := [1155,1365,1785,1995,2145,2415]

theorem finish {n : ℕ} (h : n ∈ lastTwenty) :
    (Even n ∧ n ≤ 2000) ∨ n ∈ oddBases ∨ n ∈ oddBases.map (2*·) := by
  simp only [lastTwenty, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n <;> decide

def Good (n : ℕ) : Prop :=
  ∀ P Q : ℤ, Admissible P Q → HasWitness P Q n

/-- Assembly with the precise coverage assumptions exposed. -/
theorem assemble
    (old : ∀ n : ℕ, 30 < n → n ≤ 1000 ∨ (Even n ∧ n ≤ 2000) → Good n)
    (tail : ∀ n : ℕ, 1500000 ≤ n → Good n)
    (scan : ∀ n : ℕ, 1000 < n → n < 1500000 → Squarefree n →
       n ∉ lastTwenty → Good n)
    (pairs : ∀ m ∈ oddBases, Good m ∧ Good (2*m)) :
    ∀ n : ℕ, 30 < n → Good n := by
  intro n hn P Q hp
  by_contra bad
  obtain ⟨a,b,l,hab,small,_,_,no⟩ := descendFailure hp hn bad
  apply no
  suffices g : Good l from g a b hab
  by_cases t : 1500000 ≤ l
  · exact tail _ t
  by_cases e : l ≤ 1000
  · exact old _ small.1 (.inl e)
  have sf : Squarefree l := by
    rcases minimal_shape small with h|h
    · exact h
    · simp [repeatedBases] at h
      omega
  by_cases r : l ∈ lastTwenty
  · rcases finish r with h|h|h
    · exact old _ small.1 (.inr h)
    · exact (pairs _ h).1
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
      exact (pairs _ hm).2
  exact scan _ (by omega) (by omega) sf r

#print axioms clipped
#print axioms nonreal
#print axioms realRoots
#print axioms alternating
#print axioms norm85
#print axioms finish
#print axioms assemble
end Granville.Profile41
