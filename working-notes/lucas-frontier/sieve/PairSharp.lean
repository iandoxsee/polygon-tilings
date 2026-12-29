import PairGlue
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! A sharp example for the interval operator itself. The targets used to
demonstrate sharpness are arbitrary, not asserted to be Lucas targets. -/
namespace FirstPrimes.PairGlue.Sharp

def units : List ℕ := [1,2,3,4,6,7,8,9,11,12,14,16,17,18,19,21,22,23,24,27,28,29,31,32]
def lower5 : List ℕ := [13,26]
def lower13 : List ℕ := [5,10,15,20,25,30]
def witness : List ℕ := [2,4,6,7,14,16,18,19]
def tests : List ℕ := [4,6,7,11,22,24]

def coeff (v j : ℕ) : ℕ :=
  if 16 < min (v*j%65) (65-v*j%65) then 1 else 0

def evaluate (z : ℕ → F) (v : ℕ) : F :=
  (units.map (fun j => (coeff v j : F) * z j)).sum

def sample (j : ℕ) : F := if j ∈ witness then 1 else 0

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem labels : ∀ x : Fin 33,
    (x.val ∈ units ↔ x.val.Coprime 65) ∧
    (x.val ∈ lower5 ↔ x.val≠0 ∧ 13 ∣ x.val) ∧
    (x.val ∈ lower13 ↔ x.val≠0 ∧ 5 ∣ x.val) := by
  decide +kernel

theorem planted :
    (units.all (fun v => decide (evaluate sample v=0))) = true ∧
    ((lower5 ++ lower13).all (fun v => decide (evaluate sample v=1))) = true := by
  decide +kernel

theorem certificate : units.all (fun j =>
    ((tests.map (fun v => coeff v j)).sum + coeff 5 j + coeff 13 j)%2 == 0) = true := by
  decide +kernel

private theorem swap (vs js : List ℕ) (f : ℕ → ℕ → F) :
    (vs.map fun v => (js.map (f v)).sum).sum =
      (js.map fun j => (vs.map fun v => f v j).sum).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp only [List.map_cons,List.sum_cons,ih,List.sum_map_add]

theorem necessary (z : ℕ → F) (hz : ∀ v ∈ units, evaluate z v=0) :
    evaluate z 5 = evaluate z 13 := by
  let rs := tests ++ [5,13]
  have zero (j : ℕ) (hj : j ∈ units) :
      (rs.map fun v => (coeff v j : F) * z j).sum = 0 := by
    have h := beq_iff_eq.mp (List.all_eq_true.mp certificate j hj)
    have e : (rs.map (fun v => coeff v j)).sum % 2 = 0 := by
      simpa [rs,add_assoc] using h
    have c := congrArg (fun n : ℕ => (n:F)) e
    simp only [ZMod.natCast_mod,Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_zero] at c
    rw [List.sum_map_mul_right,c,zero_mul]
  have hz' : (rs.map (evaluate z)).sum=0 := by
    unfold evaluate
    rw [swap rs units (fun v j => (coeff v j : F)*z j),List.map_congr_left zero]
    simp
  have sub : ∀ v ∈ tests, v ∈ units := by
    simp [tests,units]
  have all : tests.map (evaluate z) = tests.map (fun _ => (0:F)) :=
    List.map_congr_left fun v hv => hz v (sub v hv)
  simp only [rs,List.map_append,List.sum_append,all] at hz'
  simp at hz'
  exact (show ∀ x y : F, x+y=0 → x=y by decide) _ _ hz'

#print axioms planted
#print axioms necessary

def upperZero (z : ℕ → F) := ∀ v ∈ units, evaluate z v = 0
def fits (z : ℕ → F) (rows : List ℕ) (b : F) := ∀ v ∈ rows, evaluate z v = b

theorem sharp :
    (∃ z, upperZero z ∧ fits z lower5 0) ∧
    (∃ z, upperZero z ∧ fits z lower13 1) ∧
    ¬ ∃ z, upperZero z ∧ fits z lower5 0 ∧ fits z lower13 1 := by
  refine ⟨⟨fun _ => 0,?_,?_⟩,⟨sample,?_,?_⟩,?_⟩
  · intro v _;simp [evaluate]
  · intro v _;simp [evaluate]
  · intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp planted.1 v hv)
  · intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp planted.2 v (List.mem_append_right _ hv))
  · rintro ⟨z,hz,h5,h13⟩
    have e := necessary z hz
    rw [h13 5 (by decide),h5 13 (by decide)] at e
    exact one_ne_zero e

#print axioms labels
#print axioms sharp
end FirstPrimes.PairGlue.Sharp
