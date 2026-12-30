import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Level24

def units : List ℕ := [1,5,7,11,13,17,19,23]

def levels : List ℕ := [4,8,12,24]

def inverse (a m : ℕ) : ℕ :=
  ((List.range m).find? (fun i => a * i % m == 1)).getD 0

def coeff (b D m : ℕ) := ((m - b % m) * inverse (D * (b+1)) m) % m

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem inverse_bits :
    ∀ b ∈ [4,6], (∀ D ∈ units, (∀ m ∈ levels,
        (b+(b+1)*D*coeff b D m) % m = 0 ∧ coeff b D m < m) ∧
        ((levels.map (fun m => if 2 * coeff b D m ≥ m then 1 else 0)).sum : ℕ) % 2 = 1) ∧
    (∀ m ∈ levels, (b+1)*inverse (b+1) m % m = 1 ∧ inverse (b+1) m < m) ∧
    ((levels.map (fun m => if 2 * inverse (b+1) m > m then 1 else 0)).sum : ℕ) % 2 = 1 := by
  decide +kernel

def G (b z i : ℕ) := (b*z+i)/24

theorem floor_table :
    ∀ z ∈ units, ∀ i ∈ List.range 12,
      (i < 4 → (G 4 z i + G 6 z i) % 2 = (7*z/24) % 2) ∧
      (G 4 z i + 5*z/24) % 2 = if i < 4 ∧ z % 6 = 5 then 1 else 0 := by
  decide +kernel

-- In the inclusion-exclusion sum write j = 6k + (-D mod 6).
theorem discrepancy (D h k : ℕ) (cases : D = 6*h + 1 ∨ D + 1 = 6*h) :
    6*k + (6 - D%6) < 4*D ↔ k < 4*h := by
  omega

#print axioms inverse_bits
#print axioms floor_table
#print axioms discrepancy
end Level24
