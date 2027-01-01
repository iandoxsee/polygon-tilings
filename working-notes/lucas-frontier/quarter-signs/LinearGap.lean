import Std

/-! Final obstruction after Fourier inversion in squarefree-linear.md.
    g is the D-periodic binary trace G. The shift law at D-2 is the
    single Ramanujan sum needed in the argument. -/
namespace LinearGap

theorem twoInputs (D H : Nat) (hD : 3 ≤ D) (ho : D % 2 = 1)
    (he : H % 2 = 0) (g : Nat → Bool)
    (period : ∀ t, g (t+D) = g t)
    (gap : g (D-2+H) ≠ g (D-2))
    (flat : ∀ j, 0 < j → j < H → j % 2 = 1 → g j = false) :
    H ≤ D+1 := by
  apply Classical.byContradiction
  intro bad
  let s := H-D-2
  have eq : D-2+H = (s+D)+D := by unfold s; omega
  have hs : g s = false := flat s (by unfold s; omega) (by unfold s; omega)
    (by unfold s; omega)
  have hr : g (D-2) = false := flat _ (by omega) (by omega) (by omega)
  rw [eq, period, period, hs, hr] at gap
  exact gap rfl

theorem fold (N E : Nat) (ep : 0 < E) (g : Nat → Bool)
    (rows : ∀ k, k < E → k % 2 = 1 → ∀ i, i < N → g (k+E*i) = false)
    (e : E % 2 = 0) (r : Nat) (_ : 0 < r) (lt : r < E*N) (odd : r % 2 = 1) :
    g r = false := by
  have hi : r/E < N := (Nat.div_lt_iff_lt_mul ep).mpr (by rwa [Nat.mul_comm])
  have hk : r%E % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd r (Nat.dvd_of_mod_eq_zero e)]
    exact odd
  have h := rows _ (Nat.mod_lt r ep) hk _ hi
  rwa [Nat.mod_add_div] at h

theorem cutoff (D N E : Nat) (hD : 3 ≤ D) (ho : D % 2 = 1)
    (ep : 0 < E) (he : E % 2 = 0) (g : Nat → Bool)
    (period : ∀ t, g (t+D) = g t)
    (gap : g (D-2+E*N) ≠ g (D-2))
    (rows : ∀ k, k < E → k % 2 = 1 → ∀ i, i < N → g (k+E*i) = false) :
    E*N ≤ D+1 := by
  exact twoInputs D (E*N) hD ho (by simp [Nat.mul_mod, he]) g period gap
    (fold N E ep g rows he)

#print axioms cutoff
end LinearGap
