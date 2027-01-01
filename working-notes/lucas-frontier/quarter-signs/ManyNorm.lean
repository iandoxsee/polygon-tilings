import RecursiveNorm

namespace Granville.ManyNorm

variable {B : Type*} [CommRing B] [CharP B 2]

theorem cancel (a : B) : a+a=0 := by
  rw [← two_mul, show (2:B)=0 from CharP.cast_eq_zero B 2, zero_mul]

/-- Scalar discrepancy for a mask u and an edge matching z. -/
def op (H : B →+ B) (z : B) : B →+ B where
  toFun u := H (z*u) + H z * u
  map_zero' := by simp
  map_add' := by intros; simp only [mul_add,map_add]; abel

theorem globalBit (H : B →+ B) (z : B) : op H z 1 = 0 := by
  simp [op,cancel]

omit [CharP B 2] in
/-- Coordinate expansion of n + H d for a masked two-torsion
    point plus a designated half with zero d. -/
theorem discrepancy (H : B →+ B) (r t x y M : B) :
    M + ((H r + H t)*x + H r*y) + H ((r+t)*x + r*y) =
    M + (op H r (x+y) + op H t x) := by
  change _ = M + ((H (r*(x+y))+H r*(x+y))+(H (t*x)+H t*x))
  simp only [add_mul,mul_add,map_add]
  abel

/-- If the two matching weights coincide, the 2r by 2r problem
    reduces to one scalar map, with no restriction on the third weight. -/
theorem synchronize (Z R : B →+ B) (C : AddSubgroup B)
    (ker : ∀ a, Z a = 0 → a ∈ C)
    (global : ∀ a ∈ C, R a = 0) (x y : B)
    (first : R (x+y)+Z x=0) (second : R (x+y)+Z y=0) :
    x ∈ C ∧ y ∈ C := by
  have h : Z (x+y)=0 := by
    rw [map_add]
    have hh := congrArg₂ (· + ·) first second
    rw [add_add_add_comm,cancel,zero_add,zero_add] at hh
    exact hh
  have e := global _ (ker _ h)
  rw [e,zero_add] at first second
  exact ⟨ker _ first,ker _ second⟩

/-- At the final step a common right-hand side must be invisible
    to the selected left null functional. -/
theorem terminal (Z R : B →+ B) (C : AddSubgroup B)
    (ker : ∀ a, Z a = 0 → a ∈ C)
    (global : ∀ a ∈ C, R a = 0) {V : Type*} [AddCommGroup V]
    (w : B →+ V) (left : ∀ a, w (Z a) = 0) (x y m : B)
    (first : R (x+y)+Z x=m) (second : R (x+y)+Z y=m) : w m = 0 := by
  have h : Z (x+y)=0 := by
    rw [map_add]
    have hh := congrArg₂ (· + ·) first second
    rw [add_add_add_comm,cancel,zero_add,cancel] at hh
    exact hh
  rw [← first,global _ (ker _ h),zero_add,left]

/-- For the all-ones norm matrix, an odd weight has a left
    functional given by that same weight and kernel exactly constants. -/
theorem allOnes (H : B →+ B) (z : B) (hz : H z = 1)
    (proj : ∀ u, H (z*H u)=H u) (u : B) :
    H (z*op H z u) = 0 ∧ (op H z u = 0 → u = H (z*u)) := by
  change H (z*(H (z*u)+H z*u)) = 0 ∧ (H (z*u)+H z*u = 0 → _)
  rw [hz,one_mul,mul_add,map_add,proj,cancel]
  refine ⟨rfl,fun e => ?_⟩
  have h := congrArg (H (z*u) + ·) e
  rwa [← add_assoc,cancel,zero_add,add_zero] at h

#print axioms globalBit
#print axioms discrepancy
#print axioms synchronize
#print axioms terminal
#print axioms allOnes
end Granville.ManyNorm
