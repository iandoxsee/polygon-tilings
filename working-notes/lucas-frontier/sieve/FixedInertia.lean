import FixedOrders

/-! Two algebraic steps from the fixed-character argument. The arithmetic
input is a splitting inertia subgroup, central kernel, and a rank bound
on the unramified quotient after killing the other inertia generators. -/
namespace FirstPrimes.FixedOdd
open Module
section
variable {E H : Type*} [Group E] [Group H]

/-- The chosen section maps the second factor into E. -/
def productEquiv (π : E →* H) (σ : H →* E) (split : ∀ h, π (σ h) = h) (central : π.ker ≤ Subgroup.center E) :
    (π.ker × H) ≃* E where
  toFun x := x.1.val * σ x.2
  invFun e := (⟨e * (σ (π e))⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,split,mul_inv_cancel]⟩,π e)
  left_inv x := by
    have eq : π (x.1.val * σ x.2) = x.2 := by
      rw [map_mul, MonoidHom.mem_ker.mp x.1.property,one_mul,split]
    apply Prod.ext
    · apply Subtype.ext
      change x.1.val * σ x.2 * (σ (π (x.1.val * σ x.2)))⁻¹ = x.1.val
      rw [eq,mul_inv_cancel_right]
    · exact eq
  right_inv e := inv_mul_cancel_right e _
  map_mul' x y := by
    change x.1.val * y.1.val * σ (x.2 * y.2) = x.1.val * σ x.2 * (y.1.val * σ y.2)
    rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc y.1.val,
      ← Subgroup.mem_center_iff.mp (central y.1.property),mul_assoc]

theorem comm_of_section {F : Type*} [CommGroup F] (π : E →* F) (σ : F →* E)
    (split : ∀ h, π (σ h) = h) (central : π.ker ≤ Subgroup.center E)
    (g h : E) : g*h=h*g := by
  let e := productEquiv π σ split central
  obtain ⟨x,rfl⟩ := e.surjective g
  obtain ⟨y,rfl⟩ := e.surjective h
  rw [←map_mul,←map_mul]
  apply congrArg e
  apply Prod.ext
  · exact Subtype.ext (Subgroup.mem_center_iff.mp (central y.1.property) x.1.val)
  · exact mul_comm x.2 y.2

end
section
variable {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] [Finite A]

/-- If the unramified quotient has rank at most r, d remaining pairs
of inertia generators cost at most 2d dimensions. -/
theorem inertia_bound {r d : ℕ} (v : Fin 2 × Fin d → A)
    (small : finrank (ZMod 2) (A ⧸ Submodule.span (ZMod 2) (Set.range v)) ≤ r) :
    finrank (ZMod 2) A ≤ r + 2*d := by
  have b := finrank_range_le_card (R:=ZMod 2) v
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at b
  rw [← (Submodule.span (ZMod 2) (Set.range v)).finrank_quotient_add_finrank]
  exact Nat.add_le_add small b

end

#print axioms productEquiv
#print axioms comm_of_section
#print axioms inertia_bound
end FirstPrimes.FixedOdd
