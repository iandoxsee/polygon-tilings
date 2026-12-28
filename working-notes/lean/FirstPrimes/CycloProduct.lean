import FirstPrimes.NormLayer
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! Full (complex) cyclotomic product. The real product is its positive
square root because inverse roots give identical positive factors. -/
namespace FirstPrimes.CycloProduct
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.RankFactors
open FirstPrimes.ExplicitComparison Finset Polynomial
variable {K : Type} [Field K] {m : ℕ} {ζ : K}

theorem linear [DecidableEq K] (hm : 0<m) (hz : IsPrimitiveRoot ζ m) (X₀ : K) :
    ∏ z ∈ nthRootsFinset m (1:K), (X₀-z) = X₀^m-1 := by
  have e := congrArg (Polynomial.eval X₀) (prod_cyclotomic_eq_X_pow_sub_one hm K)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at e
  rw [← e,IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
    prod_biUnion (fun _ _ _ _ ne => IsPrimitiveRoot.disjoint ne)]
  apply prod_congr rfl
  intro i hi
  obtain ⟨j,hj⟩ := Nat.dvd_of_mem_divisors hi
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (hz.pow hm (hj.trans (mul_comm i j)))]
  simp [eval_prod]

theorem affine [DecidableEq K] (hm : 0<m) (hz : IsPrimitiveRoot ζ m) (p v : K) (nv : v≠0) :
    ∏ z ∈ nthRootsFinset m (1:K), (p+v*z) = p^m-(-v)^m := by
  calc
    _ = ∏ z ∈ nthRootsFinset m (1:K), (-v)*(p/(-v)-z) := by
      apply prod_congr rfl
      intro z _
      rw [mul_sub,mul_div_cancel₀ _ (neg_ne_zero.mpr nv)]
      ring
    _ = _ := by
      rw [prod_mul_distrib,prod_const,hz.card_nthRootsFinset,linear hm hz,div_pow,mul_sub,
        mul_div_cancel₀ _ (pow_ne_zero m (neg_ne_zero.mpr nv)),mul_one]

theorem traces [DecidableEq K] [IsAlgClosed K] [CharZero K]
    (hm : 0<m) (hz : IsPrimitiveRoot ζ m) (b v : ℤ) (nv : v≠0) :
    ∏ z ∈ nthRootsFinset m (1:K), ((b:K)+v*(z+z⁻¹)) =
      (↑(V b (-(v^2)) m - 2*(-v)^m):K) := by
  obtain ⟨p,q,hs,ht⟩ := CycloOrder.roots K b (-(v^2))
  push_cast at ht
  have pv : p*q=(v:K)^2 := by simpa using ht
  have ne : (v:K)≠0 := by exact_mod_cast nv
  have np := (mul_ne_zero_iff.mp (pv.symm ▸ pow_ne_zero 2 ne : p*q≠0)).1
  have inv : ∏ z ∈ nthRootsFinset m (1:K), (p+v*z⁻¹) =
      ∏ z ∈ nthRootsFinset m (1:K), (p+v*z) := by
    have mem (z : K) (h : z ∈ nthRootsFinset m (1:K)) : z⁻¹ ∈ nthRootsFinset m (1:K) := by
      rw [mem_nthRootsFinset hm] at *
      rw [inv_pow,h,inv_one]
    exact prod_bij (fun z _ => z⁻¹) mem (fun _ _ _ _ e => inv_injective e)
      (fun z h => ⟨_,mem z h,inv_inv _⟩) (fun _ _ => rfl)
  apply mul_left_cancel₀ (pow_ne_zero m np)
  calc
    _ = ∏ z ∈ nthRootsFinset m (1:K), (p+v*z)*(p+v*z⁻¹) := by
      rw [← show ∏ _ ∈ nthRootsFinset m (1:K), p = p^m by
        rw [prod_const,hz.card_nthRootsFinset],← prod_mul_distrib]
      apply prod_congr rfl
      intro z h
      have nz : z≠0 := fun e => by
        rw [mem_nthRootsFinset hm,e,zero_pow hm.ne'] at h
        exact zero_ne_one h
      rw [← hs]
      field_simp
      linear_combination z*pv
    _ = _ := by
      have bin := (CycloOrder.binet b (-(v^2)) p q hs
        (by push_cast;simpa using pv) m).2
      rw [prod_mul_distrib,inv,affine hm hz p v ne]
      push_cast
      rw [bin]
      have eq : ((-(v:K))^m)^2 = p^m*q^m := by
        rw [← mul_pow,pv]
        simp [← pow_mul,mul_comm m 2]
      linear_combination eq

theorem side {P C : ℤ} (h : Admissible P C) (a : ℕ) :
    0 < B P C a + 2*ExplicitComparison.coeff C a := by
  cases a with
  | zero =>
    have e : B P C 0 + 2*ExplicitComparison.coeff C 0 = P^2 + 4*C := by
      simp [B,ExplicitComparison.coeff,V];ring
    rw [e];exact h.disc
  | succ a =>
    simp only [B,ExplicitComparison.coeff,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,doubling,sub_add_cancel]
    exact sq_pos_of_ne_zero (by have := Int.odd_iff.mp (EarlyResidue.odd_trace h a);omega)

theorem primitive [DecidableEq K] [IsAlgClosed K] [CharZero K]
    {P C : ℤ} (h : Admissible P C) (a : ℕ) (hm : 1<m) (o : Odd m)
    (hz : IsPrimitiveRoot ζ m) :
    ∏ z ∈ primitiveRoots m K, ((B P C a:K)+ExplicitComparison.coeff C a*(z+z⁻¹)) =
      (A P C (2^a*m):K)^2 := by
  induction m using Nat.strong_induction_on generalizing ζ with
  | h m ih =>
    have nv : ExplicitComparison.coeff C a ≠ 0 := by
      have nc : C ≠ 0 := by have := Int.odd_iff.mp h.oddC;omega
      unfold ExplicitComparison.coeff;split
      · exact nc
      exact pow_ne_zero _ (neg_ne_zero.mpr nc)
    have mp : 0<m := by omega
    have pair := traces mp hz (B P C a) (ExplicitComparison.coeff C a) nv
    rw [NormLayer.full h a o,IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
      prod_biUnion (fun _ _ _ _ ne => IsPrimitiveRoot.disjoint ne),
      ← mul_prod_erase _ _ (Nat.one_mem_divisors.mpr mp.ne'),IsPrimitiveRoot.primitiveRoots_one,prod_singleton,
      inv_one,one_add_one_eq_two,mul_comm (ExplicitComparison.coeff C a:K)] at pair
    have nn : (↑(B P C a + 2*ExplicitComparison.coeff C a):K) ≠ 0 := by exact_mod_cast (side h a).ne'
    push_cast at nn pair
    have e := mul_left_cancel₀ nn pair
    have mem : m ∈ m.divisors.erase 1 :=
      mem_erase.mpr ⟨hm.ne',Nat.mem_divisors_self _ mp.ne'⟩
    rw [← mul_prod_erase _ _ mem,← mul_prod_erase _ (fun d => (A P C (2^a*d):K)) mem,
      mul_pow,← prod_pow] at e
    have step (d : ℕ) (hd : d ∈ (m.divisors.erase 1).erase m) :
        ∏ z ∈ primitiveRoots d K, ((B P C a:K)+ExplicitComparison.coeff C a*(z+z⁻¹)) =
        (A P C (2^a*d):K)^2 := by
      obtain ⟨ne,hh⟩ := mem_erase.mp hd
      obtain ⟨n1,hh⟩ := mem_erase.mp hh
      have dp := Nat.pos_of_mem_divisors hh
      have dvd := Nat.dvd_of_mem_divisors hh
      obtain ⟨k,hk⟩ := dvd
      exact ih d (lt_of_le_of_ne (Nat.divisor_le hh) ne) (by omega)
        (Odd.of_dvd_nat o ⟨_,hk⟩) (hz.pow mp (hk.trans (mul_comm d k)))
    rw [prod_congr rfl step] at e
    apply mul_right_cancel₀ _ e
    apply prod_ne_zero_iff.mpr
    intro i _
    apply pow_ne_zero
    exact_mod_cast (show A P C (2^a*i) ≠ 0 by
      unfold A;exact_mod_cast (part_pos _ _ _).ne')

end FirstPrimes.CycloProduct
