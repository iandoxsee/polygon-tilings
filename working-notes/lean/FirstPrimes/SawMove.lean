import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
open Finset

/-! The finite sawtooth calculation in §§4–5, using additive coordinates
r/p + s/L. Keep the value at integers, which matters for nonunits. -/
namespace FirstPrimes.SawMove

def A (x : ℚ) : ℚ :=
  Int.fract x - 1/2 + if Int.fract x = 0 then 1/2 else 0

theorem periodic (x : ℚ) (m : ℤ) : A (x + m) = A x := by
  simp only [A, Int.fract_add_intCast]

variable {p : ℕ} [NeZero p]

private theorem triangle (p : ℕ) [NeZero p] :
    (∑ j : ZMod p, (j.val : ℚ)) * 2 = (p : ℚ) * (p-1) := by
  have h : (∑ j : ZMod p, (j.val : ℚ)) = ∑ i ∈ range p, (i : ℚ) := by
    refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr a.val_lt)
      (fun a _ b _ eq => ZMod.val_injective p eq) ?_ (by intros; rfl)
    intro i hi
    exact ⟨(i : ZMod p), mem_univ _, by dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]⟩
  rw [h]
  have t := congrArg (fun n : ℕ => (n : ℚ)) (sum_range_id_mul_two p)
  push_cast [Nat.cast_sub (show 1 ≤ p from NeZero.pos p)] at t
  exact t

theorem lifts (p : ℕ) [NeZero p] (z : ℚ) (hz : 0 ≤ z) (hlt : z < 1) :
    ∑ j : ZMod p, A ((z+j.val)/p) = A z := by
  have hp : (0 : ℚ) < p := by exact_mod_cast NeZero.pos p
  have term (j : ZMod p) :
      A ((z+j.val)/p) = (z+j.val)/p - 1/2 +
        if j = 0 then (if z = 0 then 1/2 else 0) else 0 := by
    have hj : (j.val : ℚ)+1 ≤ p := by exact_mod_cast j.val_lt
    have hj0 : (0 : ℚ) ≤ j.val := by positivity
    have hf : Int.fract ((z+j.val)/p) = (z+j.val)/p :=
      Int.fract_eq_self.mpr ⟨by positivity, (div_lt_iff₀ hp).mpr (by linarith)⟩
    rw [A,hf]
    by_cases e : j = 0
    · simp [e,NeZero.ne p]
    have hpos : (0 : ℚ) < j.val := by
      exact_mod_cast Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero j).mp e)
    rw [if_neg e, if_neg (show (z+j.val)/p ≠ 0 by positivity)]
  simp_rw [term]
  rw [sum_add_distrib, sum_sub_distrib, show (∑ j : ZMod p, (z+j.val)/p) = (∑ j : ZMod p, (z+j.val))/p by simp only [div_eq_mul_inv, sum_mul], sum_add_distrib, sum_const,
    sum_const, sum_ite_eq', if_pos (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
    nsmul_eq_mul, A, Int.fract_eq_self.mpr ⟨hz,hlt⟩]
  congr 1
  field_simp
  linarith [triangle p]

theorem shift (p : ℕ) [NeZero p] (x : ℚ) (a : ℤ) :
    A (x+a/p) = A (x+((a : ZMod p).val : ℚ)/p) := by
  have hp : (0 : ℚ) < p := by exact_mod_cast NeZero.pos p
  have h := Int.emod_add_mul_ediv a p
  rw [← ZMod.val_intCast] at h
  have e := congrArg (fun i : ℤ => (i : ℚ)) h
  push_cast at e
  rw [← periodic (x+((a : ZMod p).val : ℚ)/p) (a/p)]
  congr 1
  field_simp
  linarith

theorem distribution (p : ℕ) [NeZero p] (x : ℚ) :
    ∑ j : ZMod p, A (x+(j.val : ℚ)/p) = A (p*x) := by
  let y := (p : ℚ)*x
  have hp : (0 : ℚ) < p := by exact_mod_cast NeZero.pos p
  have hv (j : ZMod p) : A (x+(j.val : ℚ)/p) =
      A ((Int.fract y + ((j + (⌊y⌋ : ZMod p)).val : ℚ))/p) := by
    have he : x+(j.val : ℚ)/p = Int.fract y/p + ((↑j.val + ⌊y⌋ : ℤ) : ℚ)/p := by
      push_cast
      field_simp
      have ht := Int.floor_add_fract y
      unfold y at *
      linarith
    rw [he, shift, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_div]
  simp_rw [hv]
  have perm := Equiv.sum_comp (Equiv.addRight (⌊y⌋ : ZMod p)) (fun j => A ((Int.fract y + (j.val : ℚ))/p))
  simp only [Equiv.coe_addRight] at perm
  rw [perm,
    lifts p _ (Int.fract_nonneg y) (Int.fract_lt_one y)]
  simp only [A, Int.fract_eq_self.mpr ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩]
  rfl

theorem recast (p : ℕ) [NeZero p] (x : ℚ) (a : ℤ) (r : ZMod p) :
    A (x + a * ((r.val : ℚ)/p)) = A (x+(((a : ZMod p)*r).val : ℚ)/p) := by
  have e := shift p x (a * r.val)
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, mul_div_assoc] at e
  exact e

theorem full (p : ℕ) [Fact p.Prime] (x : ℚ) (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    ∑ r : ZMod p, A (x + a * ((r.val : ℚ)/p)) = A (p*x) := by
  simp_rw [recast]
  exact (Equiv.sum_comp (Equiv.mulLeft₀ _ ha)
    (fun j : ZMod p => A (x+(j.val : ℚ)/p))).trans (distribution p x)

theorem deleted (p : ℕ) [Fact p.Prime] (x : ℚ) (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    ∑ r ∈ (univ : Finset (ZMod p)).erase 0, A (x + a * ((r.val : ℚ)/p)) =
      A (p*x) - A x := by
  have f := sum_erase_add univ (fun r : ZMod p => A (x + a * ((r.val : ℚ)/p))) (mem_univ 0)
  rw [full p x a ha] at f
  simpa using (eq_sub_of_add_eq f)

/-- The full lift calculation used at p=3 in (6), before summing
over the base residues. -/
theorem one_fiber (p : ℕ) [Fact p.Prime] (c d : ℤ) (hc : (c : ZMod p) ≠ 0) (x : ℚ) :
    ∑ r : ZMod p, A (c*(x+r.val/(p : ℚ))) * A (p*d*(x+r.val/(p : ℚ))) =
      A (c*(p*x)) * A (d*(p*x)) := by
  have hp : (0 : ℚ) < p := by exact_mod_cast NeZero.pos p
  have hh (r : ZMod p) : A (p*d*(x+r.val/(p : ℚ))) = A (d*(p*x)) := by
    rw [← periodic (d*(p*x)) (d*r.val)]
    push_cast
    congr 1
    field_simp
  simp_rw [hh, mul_add (c : ℚ) x]
  rw [← sum_mul, full p (c*x) c hc, show (p : ℚ)*(c*x) = c*(p*x) by ring]

def fiber (p : ℕ) [NeZero p] (c d : ℤ) (x : ℚ) :=
  ∑ r ∈ (univ : Finset (ZMod p)).erase 0,
    A (c*(x+r.val/(p : ℚ))) * A (d*(x+r.val/(p : ℚ)))

theorem fiber_eq (p : ℕ) [Fact p.Prime] (c d : ℤ) (hc : (c : ZMod p) ≠ 0) (x : ℚ) :
    fiber p c (p*d) x = (A (c*(p*x)) - A (c*x)) * A (d*(p*x)) := by
  unfold fiber
  rw [← sub_eq_of_eq_add (sum_erase_add univ (fun r : ZMod p =>
    A (c*(x+r.val/(p : ℚ))) * A (((p*d:ℤ):ℚ)*(x+r.val/(p : ℚ)))) (mem_univ 0)).symm]
  simp only [Int.cast_mul,Int.cast_natCast,one_fiber p c d hc,ZMod.val_zero,
    Nat.cast_zero,zero_div,add_zero]
  rw [sub_mul, show (p : ℚ)*d*x = d*(p*x) by ring]

def base (L : ℕ) (s : (ZMod L)ˣ) : ℚ := ((s : ZMod L).val : ℚ)/L

theorem base_eq (L : ℕ) [NeZero L] (s : (ZMod L)ˣ) (a b : ℤ)
    (h : (a : ZMod L) = b) : A (a * base L s) = A (b * base L s) := by
  have h1 := recast L 0 a s
  have h2 := recast L 0 b s
  simp only [zero_add,h] at h1 h2
  exact h1.trans h2.symm

theorem base_mul (p L : ℕ) [NeZero L] (u s : (ZMod L)ˣ)
    (hu : (u : ZMod L) = p) (c : ℤ) :
    A (c*(p*base L s)) = A (c*base L (u*s)) := by
  have h1 := recast L 0 (c*p) s
  have h2 := recast L 0 c (u*s : (ZMod L)ˣ)
  simp only [zero_add,Int.cast_mul,Int.cast_natCast, Units.val_mul,hu,mul_assoc] at h1 h2
  unfold base
  rw [Units.val_mul,hu]
  exact h1.trans h2.symm

/-- S at level pL divided by pL, in additive CRT coordinates.
The variables are r nonzero modulo p and s a unit modulo L. -/
def S (p L : ℕ) [NeZero p] [NeZero L] (c d : ℤ) :=
  ∑ s : (ZMod L)ˣ, fiber p c d (base L s)

theorem move (p L : ℕ) [Fact p.Prime] [NeZero L] (u : (ZMod L)ˣ)
    (hu : (u : ZMod L) = p) (c d t : ℤ) (hc : (c : ZMod p) ≠ 0)
    (hd : (d : ZMod p) ≠ 0) (ht : (p : ZMod L)*t = c) :
    S p L c (p*d) + S p L (p*t) d = 0 := by
  let f (s : (ZMod L)ˣ) := A (c*base L s) * A (d*base L s)
  have h (s : (ZMod L)ˣ) : fiber p c (p*d) (base L s) + fiber p (p*t) d (base L s) =
      f (u*s) - f s := by
    have hs : fiber p (p*t) d (base L s) = fiber p d (p*t) (base L s) := by
      unfold fiber
      apply sum_congr rfl
      intro r _
      exact mul_comm _ _
    have he := base_eq L s (p*t) c (by rw [Int.cast_mul,Int.cast_natCast,ht])
    rw [Int.cast_mul,Int.cast_natCast,mul_comm (p : ℚ),mul_assoc] at he
    rw [hs, fiber_eq p c d hc, fiber_eq p d t hd, he,
      base_mul p L u s hu c, base_mul p L u s hu d]
    unfold f
    ring
  unfold S
  rw [← sum_add_distrib]
  simp_rw [h, sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulLeft u) f)

def B (p L : ℕ) [NeZero p] [NeZero L] (c d : ℤ) : ℚ :=
  (p : ℚ)*L*(S p L c d - S p L c (2*d))/2

/-- The signed equality of the two B values in (4). -/
theorem move_half (p L : ℕ) [Fact p.Prime] [NeZero L] (u : (ZMod L)ˣ)
    (hu : (u : ZMod L) = p) (c d t : ℤ) (hc : (c : ZMod p) ≠ 0)
    (hd : (d : ZMod p) ≠ 0) (ht : (p : ZMod L)*t = c) (odd : (2 : ZMod p) ≠ 0) :
    B p L c (p*d) = - B p L (p*t) d := by
  have h1 := move p L u hu c d t hc hd ht
  have h2 := move p L u hu c (2*d) t hc (by
    rw [Int.cast_mul,Int.cast_ofNat]; exact mul_ne_zero odd hd) ht
  unfold B
  rw [show 2*(p*d) = (p:ℤ)*(2*d) by ring]
  rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  ring
end FirstPrimes.SawMove
