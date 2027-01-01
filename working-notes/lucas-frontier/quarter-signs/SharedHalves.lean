import ClosedOrbit

namespace Granville.SharedHalves
variable {R ι : Type*} [CommRing R] [CharP R 2]

def raw (s : Finset ι) (D : ι → ι → R) (b : ι → R) (i : ι) : R :=
  b i + ∑ j ∈ s, D i j * (b i + b j)^2

omit [CharP R 2] in
theorem row (s : Finset ι) (D : ι → ι → R) (a d : ι → R) (i : ι)
    (even : ∑ _j ∈ s, d i = 0)
    (diff : ∀ j ∈ s, D i j * (a i + a j)^2 = d i+d j+a j*(a i+a j)) :
    ∑ j ∈ s, D i j * (a i + a j)^2 =
      (∑ j ∈ s, (d j + a j ^ 2)) + a i * ∑ j ∈ s, a j := by
  calc
    _ = ∑ j ∈ s, (d i + (d j + a j ^ 2) + a i*a j) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [diff j hj]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, even,
        zero_add, Finset.mul_sum]

theorem shift (s : Finset ι) (D : ι → ι → R) (a b : ι → R) (u lam C : R) (i : ι)
    (hu : u+u^2*(∑ j ∈ s, a j) = lam)
    (h : ∑ j ∈ s, D i j * (a i + a j)^2 = C + a i * ∑ j ∈ s, a j) :
    raw s D (fun j => b j + u * a j) i =
      raw s D b i + lam*a i + u^2*C := by
  have T : ∑ j ∈ s, D i j * (b i + u*a i + (b j + u*a j))^2 =
      ∑ j ∈ s, (D i j * (b i + b j)^2 + u^2 * (D i j * (a i + a j)^2)) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show b i + u*a i + (b j + u*a j) = (b i+b j) + u*(a i+a j) by ring,
      add_sq, show (2:R) = 0 from CharP.cast_eq_zero R 2, zero_mul, zero_mul, add_zero]
    ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,h] at T
  unfold raw
  rw [T,←hu]
  ring

theorem rootWeight (u S a b p lam : R)
    (hu : u+u^2*S = lam) (hb : b^2+b = lam*(a+p)) :
    (b+u*a)^2 + (b+u*a) = lam*p + u^2*(S*a+a^2) := by
  have two : (2:R) = 0 := CharP.cast_eq_zero R 2
  linear_combination hb - a * hu + (u*a*b + u*a) * two

/-- On an even list the row sums of D + Dᵀ are one.
    This gives equality of the two orbit sums for projection. -/
theorem total (s : Finset ι) (D : ι → ι → R) (a b : ι → R) (lam p : R)
    (even : ∑ _j ∈ s, lam*p = 0)
    (rows : ∀ i ∈ s, ∑ j ∈ s, (D i j + D j i) = 1)
    (AS : ∀ i ∈ s, (b i)^2+b i = lam*(a i+p)) :
    ∑ i ∈ s, (raw s D b i + lam*a i) = 0 := by
  have two : (2:R) = 0 := CharP.cast_eq_zero R 2
  have sums :
      ∑ i ∈ s, ∑ j ∈ s, D i j * (b i + b j)^2 =
      ∑ i ∈ s, (b i)^2 := by
    simp_rw [add_sq, two, zero_mul, add_zero, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => D i j * (b j)^2),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← Finset.sum_add_distrib]
    simp_rw [← add_mul, ← Finset.sum_mul, rows i hi, one_mul]
  unfold raw
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sums,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib]
  apply Eq.trans _ even
  refine Finset.sum_congr rfl ?_
  intro i hi
  linear_combination AS i hi + (lam*a i)*two

#print axioms total
#print axioms row
#print axioms shift
#print axioms rootWeight
end Granville.SharedHalves
