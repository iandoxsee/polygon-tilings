import Init

namespace Granville.IsolatedLoss

/-- Vertices 0 through n+2, starts 0 through n. A successful test with both
    terminal coordinates zero identifies the endpoints and pins the middle. -/
theorem constant_of_isolated_losses {V : Type} (v : Nat → V) (H : V)
    (n : Nat) (ok : Nat → Prop)
    (rule : ∀ i, i ≤ n → ok i → v i = v (i+2) ∧ v (i+1) = H)
    (left : ok 0) (right : ok n)
    (apart : ∀ i, i < n → ok i ∨ ok (i+1))
    (seed : ∃ i, i < n ∧ ok i ∧ ok (i+1)) :
    ∀ j, j ≤ n+2 → v j = H := by
  have jump : ∀ i, i ≤ n → v i = v (i+2) := by
    intro i hi
    by_cases h : ok i
    · exact (rule i hi h).1
    have a : 0 < i := Nat.pos_of_ne_zero (by intro e; exact h (e.symm ▸ left))
    have b : i < n := by
      have ne : i ≠ n := fun e => h (e.symm ▸ right)
      omega
    have l : ok (i-1) := (apart (i-1) (by omega)).resolve_right (by
      rw [Nat.sub_add_cancel a]
      exact h)
    have r := (apart i b).resolve_left h
    have vl := (rule (i-1) (by omega) l).2
    rw [Nat.sub_add_cancel a] at vl
    exact vl.trans (rule (i+1) b r).2.symm
  have same : ∀ j, j ≤ n+1 → (v 0 = v 1 ↔ v j = v (j+1)) := by
    intro j
    induction j with
    | zero => intro; exact Iff.rfl
    | succ j ih =>
      intro hj
      rw [ih (by omega),jump j (by omega)]
      exact eq_comm
  obtain ⟨i,hi,o,p⟩ := seed
  have z := (rule i (by omega) o).2
  have w := (rule (i+1) hi p).2
  have first := (same (i+1) (by omega)).mpr (z.trans w.symm)
  intro j hj
  induction j with
  | zero => exact first.trans (rule 0 (Nat.zero_le n) left).2
  | succ j ih => exact ((same j (by omega)).mp first).symm.trans (ih (by omega))

#print axioms constant_of_isolated_losses
end Granville.IsolatedLoss
