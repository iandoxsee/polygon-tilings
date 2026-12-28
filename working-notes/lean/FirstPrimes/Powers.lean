import FirstPrimes.Index25
import FirstPrimes.Recurrence
import Mathlib.Algebra.Ring.Int.Parity

/-! Verify the residue hypotheses after iterated powers of five. -/
namespace FirstPrimes.Powers
open Lucas Index25

private theorem trace_step (x y : ℤ) (hx : Odd x) (hy : Odd y) :
    Odd (x * (x^4 + 5*x^2*y + 5*y^2)) := by
  apply hx.mul
  have a : Odd (x^4) := hx.pow
  have b : Odd (5*x^2*y) := ((show Odd (5:ℤ) by decide).mul hx.pow).mul hy
  have e : Odd (5*y^2) := (show Odd (5:ℤ) by decide).mul hy.pow
  rw [Int.odd_iff] at a b e ⊢
  omega

theorem odd_trace (p c : ℤ) (hp : Odd p) (hc : Odd c) (i : ℕ) :
    Odd (V p c (5^i)) := by
  induction i with
  | zero => simpa [V] using hp
  | succ i ih =>
    rw [pow_succ, V_five_step p c _ (show Odd (5:ℕ) by decide).pow]
    exact trace_step _ _ ih hc.pow

/-- The two local obstructions at the substituted parameters hold for every i. -/
theorem both (p c : ℤ) (hp : Odd p) (hc : Odd c) (i : ℕ) :
    let x : O := (V p c (5^i) : ℤ)
    let y : O := (c^(5^i : ℕ) : ℤ)
    let excludes := fun u : O => (∀ s : O, u ≠ s^2) ∧ (∀ s : O, u ≠ (2+θ)*s^2)
    excludes (x^2+y*(2-θ)) ∧ excludes (x^2+y*(2+θ)) := by
  have h : ¬ (4:ℤ) ∣ c^(5^i : ℕ) := by
    have odd : Odd (c^(5^i : ℕ)) := hc.pow
    rw [Int.odd_iff] at odd
    omega
  exact ⟨index25 _ _ (odd_trace p c hp hc i) h, index50 _ _ (odd_trace p c hp hc i) h⟩

/-- A boundary example where the stronger transfer would lose a hypothesis. -/
theorem lost_hypothesis :
    ¬ (4:ℤ) ∣ 2 ∧ V (1:ℤ) 2 5 = 31 ∧ (4:ℤ) ∣ (2:ℤ)^5 := by decide

/- The two polynomial evaluations underlying the norm identities. -/
def G (x c : ℤ) := x^5 - 5*c^2*x^3 + 5*c^4*x
def homogenized (x c : ℤ) := (G x c)^2 - c^5 * G x c - c^10

theorem specialize (x c : ℤ) :
    homogenized (x*c) c = c^10 * F x := by
  unfold homogenized G F
  ring

theorem trace_identity (p c : ℤ) :
    G (p^2+2*c) c = (V p c 5)^2 + 2*c^5 := by
  rw [V_five]
  unfold G
  ring

theorem polynomial25 (p c : ℤ) :
    U p c 25 = U p c 5 * homogenized (p^2+2*c) c := by
  rw [show 25 = 5*5 by rfl, U_five_step p c 5 (by decide)]
  unfold homogenized
  rw [trace_identity]
  ring

theorem polynomial50 (p c : ℤ) :
    V p c 25 = V p c 5 * homogenized (p^2+2*c) (-c) := by
  rw [show 25 = 5*5 by rfl, V_five_step p c 5 (by decide)]
  have h : G (p^2+2*c) (-c) = G (p^2+2*c) c := by unfold G; ring
  unfold homogenized
  rw [h, trace_identity]
  ring

end FirstPrimes.Powers
