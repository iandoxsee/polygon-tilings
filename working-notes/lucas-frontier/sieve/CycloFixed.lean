import FirstPrimes.TracePlaces

/-! Cyclotomic orders for the real split-factor argument.
For m > 3 write z = exp(2πi/m). Complex conjugation on ℤ[z]
has fixed ring exactly ℤ[z+z⁻¹]. The proof uses the quadratic
relation z² = (z+z⁻¹)z - 1 and needs no description of the full
ring of integers. Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace FirstPrimes.CycloFixed
open FirstPrimes.TracePlaces
open scoped ComplexConjugate

abbrev O (m : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {root m}
abbrev F (m : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {root m + (root m)⁻¹}

def z (m : ℕ) : O m := ⟨root m,Algebra.self_mem_adjoin_singleton _ _⟩
def theta (m : ℕ) : F m := ⟨root m + (root m)⁻¹,Algebra.self_mem_adjoin_singleton _ _⟩

variable {m : ℕ}

@[simp] theorem z_val (m : ℕ) : (z m : ℂ) = root m := rfl
@[simp] theorem theta_val (m : ℕ) : (theta m : ℂ) = root m + (root m)⁻¹ := rfl

theorem z_prim (hm : 3 < m) : IsPrimitiveRoot (z m) m := by
  have p : IsPrimitiveRoot ((O m).val (z m)) m := prim hm
  exact p.of_map_of_injective (f := (O m).val) Subtype.coe_injective

theorem conj_root (m : ℕ) : conj (root m) = (root m)⁻¹ := by
  simpa only [pow_one] using (pair m 1).1

theorem inv_mem (hm : 3 < m) : (root m)⁻¹ ∈ O m := by
  rw [← TraceDegree.inv (by omega) (prim hm)]
  exact (O m).pow_mem (z m).property _

theorem incl (hm : 3 < m) : F m ≤ O m :=
  Algebra.adjoin_singleton_le ((O m).add_mem (z m).property (inv_mem hm))

def i (hm : 3 < m) : F m →+* O m := (Subalgebra.inclusion (incl hm)).toRingHom

theorem inj (hm : 3 < m) : Function.Injective (i hm) :=
  Subalgebra.inclusion_injective (incl hm)

@[simp] theorem i_val (hm : 3 < m) (a : F m) : (i hm a : ℂ) = (a : ℂ) := Subalgebra.coe_inclusion (incl hm) a

theorem theta_image (hm : 3 < m) : i hm (theta m) = z m + z m^(m-1) := by
  exact Subtype.ext (congrArg (root m + ·) (TraceDegree.inv (by omega) (prim hm)).symm)

theorem real_fixed (a : F m) : conj (a : ℂ) = (a : ℂ) := by
  obtain ⟨a,ha⟩ := a
  change conj a = a
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    rw [hx,map_add,Complex.conj_inv,conj_root,inv_inv,add_comm]
  | algebraMap r => simp [algebraMap_int_eq]
  | add x y _ _ fx fy => rw [map_add,fx,fy]
  | mul x y _ _ fx fy => rw [map_mul,fx,fy]

theorem closed (hm : 3 < m) (a : O m) : conj (a : ℂ) ∈ O m := by
  obtain ⟨a,ha⟩ := a
  change conj a ∈ O m
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    rw [hx,conj_root]
    exact inv_mem hm
  | algebraMap r =>
    rw [algebraMap_int_eq,Int.coe_castRingHom,map_intCast]
    exact (O m).intCast_mem r
  | add x y _ _ fx fy => rw [map_add]; exact (O m).add_mem fx fy
  | mul x y _ _ fx fy => rw [map_mul]; exact (O m).mul_mem fx fy

def bar (hm : 3 < m) : O m →+* O m :=
  ((starRingEnd ℂ).comp (O m).val.toRingHom).codRestrict (O m) (closed hm)

@[simp] theorem bar_val (hm : 3 < m) (x : O m) : (bar hm x : ℂ) = conj (x : ℂ) := rfl

theorem inv (hm : 3 < m) : Function.Involutive (bar hm) :=
  fun x => Subtype.ext (Complex.conj_conj (x : ℂ))

theorem bar_z (hm : 3 < m) : bar hm (z m) = z m^(m-1) := by
  exact Subtype.ext ((conj_root m).trans (TraceDegree.inv (by omega) (prim hm)).symm)

theorem linear_form (hm : 3 < m) (x : O m) :
    ∃ a b : F m, (x : ℂ) = (a : ℂ) + (b : ℂ)*root m := by
  obtain ⟨x,hx⟩ := x
  change ∃ a b : F m, x = (a : ℂ) + (b : ℂ)*root m
  induction hx using Algebra.adjoin_induction with
  | mem t ht =>
    rw [Set.mem_singleton_iff] at ht
    exact ⟨0,1,by simp [ht]⟩
  | algebraMap r =>
    exact ⟨algebraMap ℤ (F m) r,0,by rw [Subalgebra.coe_algebraMap,Subalgebra.coe_zero,zero_mul,add_zero]⟩
  | add y w _ _ fy fw =>
    obtain ⟨a,b,rfl⟩ := fy
    obtain ⟨c,d,rfl⟩ := fw
    exact ⟨a+c,b+d,by rw [Subalgebra.coe_add,Subalgebra.coe_add]; ring⟩
  | mul y w _ _ fy fw =>
    obtain ⟨a,b,rfl⟩ := fy
    obtain ⟨c,d,rfl⟩ := fw
    refine ⟨a*c-b*d,a*d+b*c+b*d*theta m,?_⟩
    simp only [Subalgebra.coe_add,Subalgebra.coe_sub,Subalgebra.coe_mul,theta_val]
    have rel := inv_mul_cancel₀ ((prim hm).ne_zero (by omega))
    linear_combination -(b:ℂ)*(d:ℂ)*rel

theorem fixed (hm : 3 < m) (x : O m) :
    bar hm x = x ↔ ∃ a : F m, i hm a = x := by
  constructor
  · intro h
    have eq : conj (x : ℂ) = (x : ℂ) := congrArg Subtype.val h
    obtain ⟨a,b,f⟩ := linear_form hm x
    rw [f,map_add,map_mul,real_fixed,real_fixed,conj_root] at eq
    have z : (b:ℂ) = 0 := by
      by_contra nz
      have e := mul_left_cancel₀ nz (add_left_cancel eq)
      apply (prim hm).pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega)
      rw [sq]
      nth_rw 1 [← e]
      exact inv_mul_cancel₀ ((prim hm).ne_zero (by omega))
    refine ⟨a,Subtype.ext ?_⟩
    change (i hm a : ℂ) = (x:ℂ)
    rw [i_val]
    rw [f,z,zero_mul,add_zero]
  · rintro ⟨a,rfl⟩
    apply Subtype.ext
    change (bar hm (i hm a) : ℂ) = (i hm a : ℂ)
    rw [bar_val,i_val,real_fixed]

theorem int_theta (hm : 3 < m) : IsIntegral ℤ (root m + (root m)⁻¹) := by
  have h := (prim hm).isIntegral (by omega)
  exact h.add ((TraceDegree.inv (by omega) (prim hm)) ▸ h.pow (m-1))

def po (hm : 3 < m) : _root_.PowerBasis ℤ (O m) :=
  Algebra.adjoin.powerBasis' ((prim hm).isIntegral (by omega))
def pf (hm : 3 < m) : _root_.PowerBasis ℤ (F m) :=
  Algebra.adjoin.powerBasis' (int_theta hm)

@[simp] theorem po_gen (hm : 3 < m) : (po hm).gen = z m := by
  rw [po,Algebra.adjoin.powerBasis'_gen]; rfl
@[simp] theorem pf_gen (hm : 3 < m) : (pf hm).gen = theta m := by
  rw [pf,Algebra.adjoin.powerBasis'_gen]; rfl

theorem po_min (hm : 3 < m) : minpoly ℤ (po hm).gen = Polynomial.cyclotomic m ℤ := by
  rw [po_gen, ← minpoly.algHom_eq (O m).val Subtype.coe_injective,Subalgebra.val_apply,z_val]
  exact (Polynomial.cyclotomic_eq_minpoly (prim hm) (by omega)).symm

theorem pf_min (hm : 3 < m) :
    minpoly ℤ (pf hm).gen = minpoly ℤ (root m + (root m)⁻¹) := by
  rw [pf_gen, ← minpoly.algHom_eq (F m).val Subtype.coe_injective,Subalgebra.val_apply,theta_val]

#print axioms fixed
#print axioms po_min
#print axioms pf_min
end FirstPrimes.CycloFixed
