import ClosedOrbit
namespace Granville.TraceCommutator
variable {R : Type*} [CommRing R] [CharP R 2]

/-- Away from the first coordinate both row sums of the adjacency
    matrix vanish. The contribution of its two neighbours is the
    sum of their weights plus the diagonal contribution. -/
theorem neighbours (left right u c q a b : R) :
    (left + u + c + a*q) + (right + u + c + b*q) =
    (left+right) + (a+b)*q := by
  have two : (2:R) = 0 := CharP.cast_eq_zero R 2
  linear_combination (u+c)*two

omit [CharP R 2] in
/-- Commutation with the folded-path adjacency operator forces
    a constant diagonal on the tail. Any two tail vertices have
    a common non-neighbour. -/
theorem constantTail {I : Type*} (v q : I → R) (edge : I → I → R)
    (commute : ∀ i j, v i + edge i j * q j = v j + edge i j * q i)
    (far : ∀ i j, ∃ k, edge i k = 0 ∧ edge j k = 0)
    (i j : I) (near : edge i j = 1) : q i = q j := by
  obtain ⟨k,hi,hj⟩ := far i j
  have a := commute i k
  have b := commute j k
  have c := commute i j
  rw [hi, zero_mul, zero_mul, add_zero, add_zero] at a
  rw [hj, zero_mul, zero_mul, add_zero, add_zero] at b
  rw [near, one_mul, one_mul, a, b] at c
  exact (add_left_cancel c).symm

#print axioms neighbours
#print axioms constantTail
end Granville.TraceCommutator
