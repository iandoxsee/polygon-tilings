import FirstPrimes.PhaseComparison

/-! Finite cancellation for a change of lattice and integral orthogonalization. -/
namespace FirstPrimes.OddIndex
open Finset

section Sum
variable {K X H Y : Type} [Field K] [CharZero K] [AddCommGroup X] [Fintype X]
    [AddCommGroup H] [Fintype H] [Fintype Y]

omit [CharZero K] in
theorem cancel (χ : H → K) (add : ∀ x y, χ (x+y)=χ x*χ y)
    (nt : ¬ ∀ x, χ x=1) : ∑ x, χ x=0 := by
  push_neg at nt
  obtain ⟨y,hy⟩ := nt
  have e : ∑ x, χ x * χ y = ∑ x, χ x :=
    Fintype.sum_equiv (Equiv.addRight y) _ _ (fun x => (add x y).symm)
  rw [← sum_mul] at e
  exact (mul_eq_zero.mp (show (∑ x, χ x)*(χ y-1)=0 by
    rw [mul_sub,mul_one,e,sub_self])).resolve_right (sub_ne_zero.mpr hy)

/-- X is the larger discriminant group. The subgroup H acts by translations.
The surviving subset is a union of copies of H indexed by Y. -/
theorem descend (i : H → X) (q : X → K) (χ : X → H → K)
    (shift : ∀ x h, q (x+i h) = q x*χ x h)
    (add : ∀ x h j, χ x (h+j) = χ x h * χ x j)
    (keep : X → Prop) [DecidablePred keep] (test : ∀ x, keep x ↔ ∀ h, χ x h=1)
    (e : {x // keep x} ≃ Y × H) (r : Y → K)
    (flat : ∀ x, q x.1 = r (e x).1) :
    ∑ x, q x = (Fintype.card H:K) * ∑ y, r y := by
  have inner (x : X) : ∑ h, q (x+i h) =
      if keep x then (Fintype.card H:K) * q x else 0 := by
    simp only [shift,← mul_sum]
    split
    next yes => simp [(test x).mp yes,mul_comm]
    next no => rw [cancel _ (add x) (mt (test x).mpr no),mul_zero]
  have orbit (h : H) : ∑ x, q (x+i h) = ∑ x, q x :=
    Fintype.sum_equiv (Equiv.addRight (i h)) _ _ (fun _ => rfl)
  have avg : ∑ x, q x = ∑ x, if keep x then q x else 0 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=K) |>.mpr (Fintype.card_pos (α:=H)).ne')
    calc
      _ = ∑ _ : H, ∑ x, q x := by simp
      _ = ∑ h : H, ∑ x, q (x+i h) := sum_congr rfl (fun h _ => (orbit h).symm)
      _ = _ := by rw [sum_comm];simp only [inner,mul_ite,mul_zero,mul_sum]
  rw [avg,← Fintype.sum_subtype_add_sum_subtype keep]
  have no : ∀ x : {x // ¬keep x}, ¬keep x.val := fun x => x.property
  simp only [no,if_false,Subtype.property,if_true,sum_const_zero,add_zero]
  calc
    _ = ∑ z : Y × H, r z.1 := Fintype.sum_equiv e _ _ flat
    _ = _ := by rw [Fintype.sum_prod_type];simp [mul_sum]

end Sum

section Lattice
variable {L ι : Type} [AddCommGroup L] (b : L →+ L →+ ℤ)

def Same (x y : L) : Prop := ∃ z : L, x=y+(2:ℤ) • z

theorem trans {x y z : L} (xy : Same x y) (yz : Same y z) : Same x z := by
  obtain ⟨p,rfl⟩ := xy
  obtain ⟨q,rfl⟩ := yz
  exact ⟨q+p,by rw [smul_add,add_assoc]⟩

theorem pair {x y u v : L} (xu : Same x u) (yv : Same y v) :
    b x y % 2 = b u v % 2 := by
  obtain ⟨p,rfl⟩ := xu
  obtain ⟨q,rfl⟩ := yv
  simp only [map_add,map_zsmul,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,
    zsmul_eq_mul];norm_num

def step (x y : L) := b x x • y - b x y • x

theorem pivot {x y : L} (o : Odd (b x x)) (ev : Even (b x y)) : Same (step b x y) y := by
  obtain ⟨k,hk⟩ := o
  obtain ⟨l,hl⟩ := ev
  refine ⟨k • y - l • x,?_⟩
  rw [step,hk,hl,← two_mul,add_smul,one_smul,smul_sub,mul_smul,mul_smul]
  abel

theorem perp (x y : L) : b x (step b x y)=0 := by
  rw [step,map_sub,map_zsmul,map_zsmul];simp [mul_comm]

/-- From an orthonormal family modulo two, obtain a mutually orthogonal
family with exactly the same reductions, using only integral operations. -/
theorem orthogonalize [Fintype ι] (sym : ∀ x y, b x y = b y x)
    (v : ι → L) (diag : ∀ i, Odd (b (v i) (v i)))
    (off : ∀ i j, i≠j → Even (b (v i) (v j))) :
    ∃ w : ι → L, (∀ i, Same (w i) (v i)) ∧ (∀ i, Odd (b (w i) (w i))) ∧
      ∀ i j, i≠j → b (w i) (w j)=0 := by
  classical
  have aux (s : Finset ι) : ∃ w : ι → L, (∀ i, Same (w i) (v i)) ∧
      ∀ i ∈ s, ∀ j, i≠j → b (w i) (w j)=0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v,fun _ => ⟨0,by simp⟩,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨w,same,per⟩ := ih
      let z (j : ι) := if j=i ∨ j∈s then w j else step b (w i) (w j)
      have zi : z i=w i := if_pos (.inl rfl)
      refine ⟨z,?_,?_⟩
      · intro j
        unfold z;split
        · exact same j
        next n =>
          apply trans _ (same j)
          apply pivot
          · rw [Int.odd_iff,pair b (same i) (same i)];exact Int.odd_iff.mp (diag i)
          · rw [Int.even_iff,pair b (same i) (same j)]
            exact Int.even_iff.mp (off _ _ (fun e => n (.inl e.symm)))
      · intro k hk j ne
        rcases mem_insert.mp hk with rfl|mem
        · rw [zi]
          unfold z;split
          next t => rw [sym];exact per j (t.resolve_left ne.symm) _ ne.symm
          exact perp _ _ _
        · rw [show z k=w k from if_pos (.inr mem)]
          unfold z;split
          · exact per k mem j ne
          rw [step,map_sub,map_zsmul,map_zsmul,per k mem j ne,
            per k mem i (fun e => hi (e ▸ mem))];simp
  obtain ⟨w,t,r⟩ := aux univ
  refine ⟨w,t,?_,fun i => r i (mem_univ _)⟩
  intro i
  rw [Int.odd_iff,pair b (t i) (t i)];exact Int.odd_iff.mp (diag i)

end Lattice
end FirstPrimes.OddIndex
