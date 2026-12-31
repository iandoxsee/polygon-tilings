import CycloPlaces

/-! Cyclotomic conjugates stay in the integral order. The constant
coordinate of its power basis also detects that 2 does not divide 1.
Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace FirstPrimes.CycloFixed

variable {m : ℕ}

/-- The image of the generator is a power of the same root of unity. -/
theorem full_mem (hm : 3 < m) (j : Fin (pf hm).dim) (x : O m) :
    full hm j x ∈ O m := by
  have hx : x ∈ Algebra.adjoin ℤ {(po hm).gen} := by
    rw [(po hm).adjoin_gen_eq_top]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    rw [Set.mem_singleton_iff] at ha
    rw [ha,po_gen,full_z]
    exact (O m).pow_mem (z m).property _
  | algebraMap r =>
    rw [algebraMap_int_eq,Int.coe_castRingHom,map_intCast]
    exact (O m).intCast_mem _
  | add a b _ _ ha hb => rw [map_add]; exact (O m).add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact (O m).mul_mem ha hb

def rho (hm : 3 < m) (j : Fin (pf hm).dim) : O m →+* O m :=
  (full hm j).codRestrict (O m) (full_mem hm j)

theorem rho_val (hm : 3 < m) (j : Fin (pf hm).dim) (x : O m) :
    (O m).val (rho hm j x) = full hm j x := rfl

theorem nonunit_two (hm : 3 < m) : ¬ (2:O m) ∣ 1 := by
  let k : Fin (po hm).dim := ⟨0,(po hm).dim_pos⟩
  let L := (po hm).basis.coord k
  have e : (po hm).basis k = 1 := by
    rw [(po hm).basis_eq_pow,show k.val=0 by rfl,pow_zero]
  have one : L 1 = 1 := by
    rw [←e,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same]
  rintro ⟨x,h⟩
  apply Int.not_even_one
  exact ⟨L x,by rw [←map_add,←two_mul,←h,one]⟩

#print axioms rho_val
#print axioms nonunit_two
end FirstPrimes.CycloFixed
