import PairSpan
namespace FirstPrimes.PairSpan

def eligible (p s : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime s ∧ 2 < p ∧ p < s ∧ 21 ≤ p*s ∧ p*s ≤ 300

instance (p s : ℕ) : Decidable (eligible p s) := by unfold eligible; infer_instance

def passed (p : ℕ) : Bool :=
  (List.range 301).all fun s => if eligible p s then check p s else true

theorem finite : (List.range 18).all passed = true := by native_decide

theorem verified {p s : ℕ} (h : eligible p s) : check p s = true := by
  have ⟨_,_,hp,hs,_,hi⟩ := h
  have pb : p < 18 := by
    by_contra! h'
    have : 18*18 ≤ p*s := Nat.mul_le_mul h' (by omega)
    omega
  have sb : s < 301 := by
    have := Nat.mul_le_mul_right s (show 1 ≤ p by omega)
    omega
  have v := List.all_eq_true.mp finite p (List.mem_range.mpr pb)
  have w := List.all_eq_true.mp v s (List.mem_range.mpr sb)
  simpa [h] using w

theorem no_solution {p s a l : ℕ} (h : eligible p s) (ha : a < p*s)
    (hl : l ≤ p*s) (hc : code (p*s) l = true) (x : ℕ → Bit) :
    ¬ Fits p s a l x := excluded_of_check (verified h) ha hl hc x

#print axioms no_solution
end FirstPrimes.PairSpan
