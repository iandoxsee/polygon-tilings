import LatticeGauss
import CycloFixed

/-! Odd radicals directly in the order of odd conductor.
The product of the signed Gauss sums avoids adjoining a fourth root of
unity. Its residue is one even before passing to a field.
Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace FirstPrimes.CycloFixed
open LatticeRoots Finset
variable {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    {t : A} {m D : ℕ}

omit [CharZero A] in
theorem gauss_odd {k : Type} [Field k] [Fintype k] [DecidableEq k]
    {ψ : AddChar k A} (np : ψ ≠ 1) :
    (2:A) ∣ gaussSum ((quadraticChar k).ringHomComp (Int.castRingHom A)) ψ - 1 := by
  let χ := (quadraticChar k).ringHomComp (Int.castRingHom A)
  have local_dvd (x : k) :
      (2:A) ∣ χ x * ψ x + ψ x - (if x=0 then 1 else 0) := by
    by_cases hx : x=0
    · subst x; simp [χ,AddChar.map_zero_eq_one]
    rw [if_neg hx,sub_zero]
    rcases quadraticChar_dichotomy hx with h|h
    · simp only [χ,MulChar.ringHomComp_apply,h,map_one,one_mul,←two_mul]
      exact dvd_mul_right _ _
    · simp [χ,h]
  have tot := Finset.dvd_sum (s:=univ) (fun x _ => local_dvd x)
  rw [sum_sub_distrib,sum_add_distrib,AddChar.sum_eq_zero_of_ne_one np,add_zero] at tot
  simp only [sum_ite_eq',mem_univ,if_true] at tot
  exact tot

theorem prime_signed_root (conj : A →+* A) {p : ℕ} (hp : Nat.Prime p)
    (op : Odd p) (ht : IsPrimitiveRoot t p) (it : conj t*t=1) :
    ∃ c : A, c^2=(ZMod.χ₄ p : A)*(p:A) ∧ (ZMod.χ₄ p : A)*conj c=c ∧ (2:A) ∣ c-1 := by
  letI := Fact.mk hp
  have ch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];have := Nat.odd_iff.mp op;omega
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom A)
  let ψ := AddChar.zmodChar p ht.pow_eq_one
  have nx : χ ≠ 1 := by
    obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one' ch
    refine MulChar.ne_one_iff.mpr ⟨x,?_⟩
    simp only [χ,MulChar.ringHomComp_apply,hx,map_neg,map_one]
    norm_num
  have np : ψ ≠ 1 := by
    apply (AddChar.zmod_char_ne_one_iff p ψ).mpr
    simpa only [ψ,AddChar.zmodChar_apply,ZMod.val_one,pow_one] using ht.ne_one hp.one_lt
  let g := gaussSum χ ψ
  have hg : g^2=χ (-1)*(p:A) := by
    conv => rhs; rhs; rw [←ZMod.card p]
    exact gaussSum_sq nx ((quadraticChar_isQuadratic _).comp _)
      (AddChar.zmodChar_primitive_of_primitive_root p ht)
  have bg : χ (-1)*conj g=g := gauss_bar conj ht it
  have val : χ (-1) = (Int.castRingHom A) (ZMod.χ₄ p) := by
    rw [show χ (-1) = (Int.castRingHom A) (quadraticChar (ZMod p) (-1)) by rfl,
      quadraticChar_neg_one ch,ZMod.card]
  rw [val] at hg bg
  exact ⟨g,hg,bg,gauss_odd np⟩

theorem signed_root (conj : A →+* A) (ht : IsPrimitiveRoot t m)
    (it : conj t*t=1) (om : Odd m) (dd : D ∣ m) :
    ∃ c : A, c^2=(ZMod.χ₄ D : A)*(D:A) ∧ (ZMod.χ₄ D : A)*conj c=c ∧ (2:A) ∣ c-1 := by
  induction D using Nat.recOnMul with
  | zero => exact (om.pos.ne' (zero_dvd_iff.mp dd)).elim
  | one => exact ⟨1,by simp⟩
  | prime p hp =>
    have h : IsPrimitiveRoot (t^(m/p)) p := ht.pow om.pos (Nat.div_mul_cancel dd).symm
    exact prime_signed_root conj hp (om.of_dvd_nat dd) h (inverse_pow it _)
  | mul x y hx hy =>
    have dx : x ∣ m := (dvd_mul_right x y).trans dd
    have dy : y ∣ m := (dvd_mul_left y x).trans dd
    obtain ⟨u,su,bu,du⟩ := hx dx
    obtain ⟨v,sv,bv,dv⟩ := hy dy
    refine ⟨u*v,?_,?_,?_⟩
    · rw [mul_pow,su,sv,Nat.cast_mul,Nat.cast_mul,map_mul,Int.cast_mul]
      ring
    · rw [Nat.cast_mul,map_mul,Int.cast_mul,map_mul,mul_mul_mul_comm,bu,bv]
    · rw [show u*v-1 = (u-1)*v+(v-1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left du _) dv

theorem norm_root (hm : 3<m) (om : Odd m) (_sf : Squarefree D) (dd : D∣m) (mod4 : D%4=1) :
    ∃ c : O m, c^2=(D:O m) ∧ bar hm c=c ∧ (2:O m) ∣ c-1 := by
  have iz : bar hm (z m)*z m=1 := by
    rw [bar_z,←pow_succ,Nat.sub_add_cancel (by omega), (z_prim hm).pow_eq_one]
  simpa only [ZMod.χ₄_nat_one_mod_four mod4,Int.cast_one,one_mul] using
    signed_root (bar hm) (z_prim hm) iz om dd

theorem norm_root_neg (hm : 3<m) (om : Odd m) (_sf : Squarefree D) (dd : D∣m) (mod4 : D%4=3) :
    ∃ c : O m, c^2= -(D:O m) ∧ bar hm c= -c ∧ (2:O m) ∣ c-1 := by
  have iz : bar hm (z m)*z m=1 := by
    rw [bar_z,←pow_succ,Nat.sub_add_cancel (by omega), (z_prim hm).pow_eq_one]
  obtain ⟨c,sq,b,d⟩ := signed_root (bar hm) (z_prim hm) iz om dd
  rw [ZMod.χ₄_nat_three_mod_four mod4,Int.cast_neg,Int.cast_one,neg_one_mul] at sq b
  exact ⟨c,sq,neg_eq_iff_eq_neg.mp b,d⟩

#print axioms norm_root_neg
#print axioms norm_root
end FirstPrimes.CycloFixed
