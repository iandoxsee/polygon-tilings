import HalfProjection
namespace FirstPrimes.HalfProjection
open Finset
variable {G : Type*} [CommGroup G] [Fintype G]
/-- Pair y with b/y. The off-diagonal terms cancel even if the
involution has fixed points. -/
theorem diagonal [DecidableEq G] (H : G → Bit) (b : G) :
    (∑ y, H y * H (b/y)) = ∑ y, if y*y=b then H y * H y else 0 := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  apply sum_involution (fun y _ => b/y)
  · intro y hy
    have e : b / (b/y) = y := div_div_cancel _ _
    by_cases hy : y*y=b
    · have eq : b/y=y := by rw [← hy,mul_div_cancel_right]
      rw [eq, eq, twice]
    · have h2 : b/y * (b/y) ≠ b := by
        intro he
        rw [div_mul_div_comm, div_eq_iff_eq_mul] at he
        exact hy (mul_left_cancel he).symm
      rw [e, if_neg hy, if_neg h2, mul_comm (H (b/y)), twice]
  · intro y hy nz h
    have e := (div_eq_iff_eq_mul.mp h).symm
    exact nz (by rw [if_pos e,h,sub_self])
  · intros; simp
  · intros; exact div_div_cancel _ _

theorem project_inverse (H : G → Bit) (z : G)
    (anti : ∀ y, H (z*y) = H y + 1)
    (sq : z*z=1)
    (fibres : ∀ y u : G, y*y=u*u → y=u ∨ y=z*u)
    (x : G) (hx : ∃ u, u*u=x⁻¹) :
    project H (fun y => H y⁻¹) x = 1 := by
  classical
  unfold project
  simp only [mul_inv_rev, ← div_eq_mul_inv]
  rw [diagonal]
  have rep : ∃ u, u*u=x⁻¹ ∧ H u=1 := by
    obtain ⟨u,hu⟩ := hx
    by_cases h : H u = 1
    · exact ⟨u,hu,h⟩
    · have zero : H u=0 := by
        have : ∀ t : Bit, t ≠ 1 → t=0 := by decide
        exact this _ h
      exact ⟨z*u, by rw [mul_mul_mul_comm, sq, one_mul, hu], by rw [anti,zero,zero_add]⟩
  obtain ⟨u,hu,bit⟩ := rep
  rw [sum_eq_single u]
  · rw [if_pos hu,bit,one_mul]
  · intro y _ hy
    split
    · next ey =>
      have eq := (fibres y u (ey.trans hu.symm)).resolve_left hy
      rw [eq,anti,bit,twice,zero_mul]
    · rfl
  · simp

theorem project_nonsquare (H : G → Bit) (x : G) (hx : ¬∃ u, u*u=x⁻¹) :
    project H (fun y => H y⁻¹) x = 0 := by
  classical
  unfold project
  simp only [mul_inv_rev, ← div_eq_mul_inv]
  rw [diagonal]
  apply sum_eq_zero
  intro y _
  exact if_neg (fun e => hx ⟨y,e⟩)

#print axioms diagonal
#print axioms project_inverse
#print axioms project_nonsquare
end FirstPrimes.HalfProjection
