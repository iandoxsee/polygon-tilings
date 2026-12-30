/-!
The finite obstruction at 13 for (P,Q) = (10,3).
Ian Doxsee used Astra 6.3 extensively. Codex assisted with formalization.
The field, the norm formula and the reduction of D are paper inputs.
Use natural representatives of residues. Here 12 represents −1.
-/
namespace ModThirteen
set_option maxHeartbeats 0

/-- Nonzero squares modulo 13, computed directly. -/
def qr (x : Nat) : Bool :=
  (List.range 12).any fun i => ((i+1)*(i+1))%13 == x%13

private theorem table : (List.range 13).all (fun x =>
    (List.range 13).all (fun y =>
      ((!(qr x && qr y)) || qr (x*y)) &&
      (!(qr (x*(y*y))) || qr x))) = true := by decide +kernel

private theorem rules (x y : Nat) :
    (qr x = true → qr y = true → qr (x*y) = true) ∧
    (qr (x*(y*y)) = true → qr x = true) := by
  have hx := List.mem_range.mpr (Nat.mod_lt x (by decide : 0 < 13))
  have hy := List.mem_range.mpr (Nat.mod_lt y (by decide : 0 < 13))
  have h := List.all_eq_true.mp (List.all_eq_true.mp table _ hx) _ hy
  have xy : qr (x%13 * (y%13)) = qr (x*y) := by
    unfold qr
    rw [← Nat.mul_mod]
  have xyy : qr (x%13 * (y%13 * (y%13))) = qr (x*(y*y)) := by
    unfold qr
    rw [Nat.mul_mod (x%13), Nat.mod_mod, ← Nat.mul_mod y y, ← Nat.mul_mod x]
  have red (z : Nat) : qr (z%13) = qr z := by unfold qr; rw [Nat.mod_mod]
  rw [xy, xyy, red x, red y] at h
  cases hx' : qr x <;> cases hy' : qr y <;>
    simp_all

private theorem qr_pow (x k : Nat) (hx : qr x = true) : qr (x^k) = true := by
  induction k with
  | zero => rw [Nat.pow_zero]; decide
  | succ k ih =>
    rw [Nat.pow_succ]
    exact (rules _ _).1 ih hx

/-- For the quadratic descent, the only powers now needed are powers of 3.
The eight signed possibilities are encoded by a positive absolute value and
a multiplier congruent to 1 or −1. -/
theorem remaining (x u s t k : Nat)
    (hx : x = 1 ∨ x = 2 ∨ x = 11 ∨ x = 22)
    (hs : s = 1 ∨ s = 12) (ht : t = 1 ∨ t = 12)
    (heq : (s*x*(u*u))%13 = (t*3^k)%13) : x%3 = 1 := by
  have ht' : qr t = true := by rcases ht with rfl | rfl <;> decide
  have hp := (rules _ _).1 ht' (qr_pow 3 k (by decide))
  have h : qr (s*x) = true := by
    apply (rules (s*x) u).2
    unfold qr at *
    rw [heq]
    exact hp
  rcases hs with rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl <;>
    first | decide | exact absurd h (by decide)

#print axioms remaining
end ModThirteen
