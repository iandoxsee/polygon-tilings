import Mathlib.NumberTheory.ArithmeticFunction

/-! Cyclic binary character actions and digit tests.
The arithmetic hypotheses are inputs. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.JointShift

variable {V : Type*} [AddCommGroup V] (g : V →+ V)
    (two : ∀ x : V, x + x = 0)

def D : V →+ V := g + AddMonoidHom.id V

theorem comm (x : V) : D g (g x) = g (D g x) := by
  change g (g x) + g x = g (g x + x)
  rw [map_add]

include two
theorem dyadic (a : ℕ) (x : V) :
    (D g)^[2^a] x = g^[2^a] x + x := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ, mul_two, Function.iterate_add_apply, ih, ih,
      Function.iterate_add_apply]
    have ad : ∀ n : ℕ, ∀ v w, g^[n] (v+w) = g^[n] v + g^[n] w := by
      intro n v w
      induction n with
      | zero => rfl
      | succ n hn => simp only [Function.iterate_succ_apply', hn, map_add]
    rw [ad, add_assoc, ← add_assoc (g^[2^a] x), two, zero_add]

/-- Fixed characters invisible to a test must vanish. An invariant test
therefore rules out any nonconstant orbit in a binary 2-power action. -/
theorem noVariation (a : ℕ) (period : ∀ x, g^[2^a] x = x)
    {W : Type*} [AddCommGroup W] (ev : V →+ W) (inv : ∀ x, ev (g x) = ev x)
    (detect : ∀ x, g x = x → ev x = 0 → x = 0) (x : V) : g x = x := by
  have aux : ∀ n : ℕ, ∀ y, ev y = 0 → (D g)^[n] y = 0 → y = 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih =>
      intro y e h
      rw [Function.iterate_succ_apply] at h
      have z := ih (D g y) (by change ev (g y + y) = 0; rw [map_add, inv, e, zero_add]) h
      change g y + y = 0 at z
      exact detect y (add_right_cancel (z.trans (two y).symm)) e
  have z := aux (2^a) (D g x) (by
    change ev (g x + x) = 0
    rw [map_add, inv, ← map_add, two, map_zero]) (by rw [dyadic g two, period, two])
  exact add_right_cancel (z.trans (two x).symm)

theorem oddStep {x w : V} {a u : ℕ} (hu : Odd u)
    (h : (D g)^[2^a] x = w) (hw : g w = w) :
    g^[2^a*u] x + x = w := by
  rw [dyadic g two] at h
  have R : g^[2^a] x = w + x := by rw [← h, add_assoc, two, add_zero]
  have F : g^[2^a] w = w := Function.iterate_fixed hw _
  have B : g^[2^a] (w+x) = x := by
    rw [← R, ← Function.iterate_add_apply, ← mul_two, ← pow_succ]
    have e : (D g)^[2^(a+1)] x = 0 := by
      rw [pow_succ, mul_two, Function.iterate_add_apply, dyadic g two, dyadic g two, h, F, two]
    rw [dyadic g two] at e
    exact add_right_cancel (e.trans (two x).symm)
  obtain ⟨k,rfl⟩ := hu
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show 2^a*(2*(k+1)+1) = 2^a + (2^a + 2^a*(2*k+1)) by ring,
      Function.iterate_add_apply, Function.iterate_add_apply,
      show g^[2^a*(2*k+1)] x = w+x by rw [← ih, add_assoc, two, add_zero], B, R,
      add_assoc, two, add_zero]

#print axioms dyadic
#print axioms noVariation
#print axioms oddStep
end FirstPrimes.JointShift
