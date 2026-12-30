import Mathlib.NumberTheory.ArithmeticFunction

/-! Odd order comparison and folded doubling. Arithmetic inputs are hypotheses.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.OddBridge
variable {V : Type*} [AddCommGroup V] (g : V →+ V)
def diff : V →+ V := g + AddMonoidHom.id V

theorem oddConstant (x : V) (h : g (diff g x) = diff g x)
    {n : ℕ} (odd : Odd n) (period : g^[n] x = x) : g x = x := by
  have p : g (g x) = x := by
    change g (g x + x) = g x + x at h
    rw [map_add, add_comm (g x) x] at h
    exact add_right_cancel h
  have ev : ∀ m : ℕ, g^[2*m] x = x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, show g^[2] x = x from p, ih]
  obtain ⟨m, rfl⟩ := odd
  rw [← Nat.succ_eq_add_one, Function.iterate_succ_apply', ev] at period
  exact period

theorem periodDiff (x : V) (n : ℕ) :
    g^[n] (diff g x) = diff g (g^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    change g (g _ + _) = g (g _) + g _
    rw [map_add]
    rfl

theorem nilpotent (x : V) {n : ℕ} (odd : Odd n) (period : g^[n] x = x)
    (k : ℕ) (kill : (diff g)^[k] x = 0) : g x = x := by
  induction k generalizing x with
  | zero =>
    change x = 0 at kill
    rw [kill, map_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply] at kill
    exact oddConstant g x (ih _ (by rw [periodDiff, period]) kill) odd period

/-- Positivity gives membership in C. The class annihilator kills that subspace. -/
theorem bridge (C : V → Prop) (ann : ∀ v, C v → (diff g)^[4] v = 0)
    (x : V) (pos : C (diff g x)) {n : ℕ} (odd : Odd n)
    (period : g^[n] x = x) : g x = x := by
  exact nilpotent g x odd period 5 (ann _ pos)

/-- An invariant set on one side of one third must be empty. -/
theorem emptyInterval (N : ℕ) (I : Finset ℕ)
    (domain : ∀ x ∈ I, 0 < x ∧ 2*x < N)
    (side : (∀ x ∈ I, 3*x < N) ∨ (∀ x ∈ I, N < 3*x))
    (stable : ∀ x ∈ I, min (2*x) (N - 2*x) ∈ I) : I = ∅ := by
  by_contra h
  have ne := Finset.nonempty_iff_ne_empty.mpr h
  rcases side with l|r
  · have hx := I.max'_mem ne
    have a := Finset.le_max' I _ (stable _ hx)
    have b := l _ hx
    have c := domain _ hx
    omega
  · have hx := I.min'_mem ne
    have a := Finset.min'_le I _ (stable _ hx)
    have b := r _ hx
    omega


/-- Every direction gives an ordinary character. If the doubling difference
kills these characters, its own value is invariant under all directions. -/
theorem allDirections {G : Type*} (act : G → V →+ V) (C : V → Prop)
    (comm : ∀ h x, g (act h x) = act h (g x))
    (kill : ∀ y, C y → g y = y)
    (fixed : ∀ y, C y → (∀ h, act h y = y) → y = 0)
    (two : ∀ y : V, y + y = 0) (x : V) (self : C (diff g x))
    (other : ∀ h, C (diff (act h) x)) : g x = x := by
  have f : ∀ h, act h (diff g x) = diff g x := by
    intro h
    have a := kill _ (other h)
    change g (act h x + x) = act h x + x at a
    rw [map_add, comm] at a
    change act h (g x + x) = g x + x
    rw [map_add]
    apply add_right_cancel (b := g x)
    rw [add_right_comm, a, add_right_comm (g x), two, zero_add, add_right_comm, two, zero_add]
  exact add_right_cancel ((fixed _ self f).trans (two x).symm)

#print axioms bridge
#print axioms emptyInterval
#print axioms allDirections
end FirstPrimes.OddBridge
