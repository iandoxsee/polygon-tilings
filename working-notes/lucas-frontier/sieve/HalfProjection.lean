import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Half-interval projection. The finite group proof is separated from
the hypotheses on the crossing equations and the arithmetic characters. -/
namespace FirstPrimes.HalfProjection
open Finset

abbrev Bit := ZMod 2
variable {G : Type*} [CommGroup G] [Fintype G]

lemma twice (x : Bit) : x+x=0 := by
  have t : (2 : Bit)=0 := by decide
  rw [← two_mul,t,zero_mul]

def project (H f : G → Bit) (x : G) : Bit := ∑ y, H y * f (y*x)

/-- On an even function, projection is constant. The difference of
the two half sets is a union of pairs. -/
theorem even_project (H f : G → Bit) (z : G)
    (anti : ∀ y, H (z*y) = H y + 1)
    (even : ∀ y, f (z*y) = f y) (sq : z*z=1) (x : G) :
    project H f x = project H f 1 := by
  have nz : z ≠ 1 := by
    intro he
    have h := anti 1
    rw [he, one_mul] at h
    exact one_ne_zero (add_left_cancel (show H 1 + 1 = H 1 + 0 by rw [← h, add_zero]))
  have e : project H f x = ∑ y, H (y/x)*f y := by
    unfold project
    have r := Equiv.sum_comp (Equiv.mulRight x) (fun y => H (y/x)*f y)
    simpa using r
  rw [e]
  simp only [project, mul_one]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  apply sum_involution (fun y _ => z*y)
  · intro y _
    rw [mul_div_assoc, anti, anti, even, add_mul, add_mul, add_sub_add_right_eq_sub, twice]
  · intro y _ _ h
    exact nz (mul_right_cancel (h.trans (one_mul y).symm))
  · intros; simp
  · intros; rw [← mul_assoc, sq, one_mul]

def contrast (H : G → Bit) (d : G) (f : G → Bit) (x : G) :=
  project H f (d*x) - project H f x

lemma contrast_add (H f g : G → Bit) (d x : G) :
    contrast H d (fun y => f y + g y) x =
    contrast H d f x + contrast H d g x := by
  simp only [contrast, project, mul_add, sum_add_distrib]
  ring

lemma contrast_sum (H f : G → Bit) (d : G) (b : Bit)
    (law : ∀ x, contrast H d f x = b) (l : List G) (x : G) :
    contrast H d (fun y => (l.map (fun i => f (y*i))).sum) x =
    (l.length : Bit) * b := by
  induction l with
  | nil => simp [contrast, project]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    rw [contrast_add H (fun y => f (y*i)) (fun y => (l.map (fun j => f (y*j))).sum),
        ih, add_comm]
    have e := law (x*i)
    simp only [contrast, project, mul_assoc] at e ⊢
    rw [e]

theorem parity (H f R : G → Bit) (z d : G) (l : List G) (b : Bit)
    (anti : ∀ y, H (z*y) = H y + 1)
    (sq : z*z=1)
    (law : ∀ x, contrast H d f x = 1)
    (right : ∀ x, contrast H d R x = b)
    (even : ∀ y,
      (l.map (fun i => f (z*y*i))).sum + R (z*y) =
      (l.map (fun i => f (y*i))).sum + R y) :
    (l.length : Bit) = b := by
  have eq := even_project H (fun y => (l.map (fun i => f (y*i))).sum + R y)
     z anti even sq (d*1)
  have h : contrast H d (fun y => (l.map (fun i => f (y*i))).sum + R y) 1 = 0 :=
    sub_eq_zero.mpr eq
  rw [contrast_add H (fun y => (l.map (fun i => f (y*i))).sum) R,
      contrast_sum H f d 1 law, mul_one, right] at h
  exact add_right_cancel (h.trans (twice b).symm)

#print axioms even_project
#print axioms contrast_sum
#print axioms parity
end FirstPrimes.HalfProjection
