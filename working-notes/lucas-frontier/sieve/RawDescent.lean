import OddRaw
import SplitCutoff
import LiftDescent
import LiftProduct

/-! Descend the full odd trace, without requiring an independent
constancy hypothesis at the lower level. Ian Doxsee used Astra 6.3
extensively. -/
namespace FirstPrimes.RawDescent
open Finset FourierFilter SplitDegree SplitCutoff OddRaw
variable {K : Type*} [Field K] [CharP K 2] {N D M : ℕ} {z x w : K}

theorem fourth (a : K) : (1+a)^4 = 1+a^4 := by
  rw [show 4 = 2*2 by rfl, pow_mul, pow_mul, CharTwo.add_sq, CharTwo.add_sq, one_pow, one_pow]

theorem fraction (a : K) (ne : a ≠ 1) : a/(1+a) = 1+(1+a)⁻¹ := by
  have dn : 1+a ≠ 0 := by rw [Ne, CharTwo.add_eq_zero]; exact Ne.symm ne
  rw [div_eq_iff dn, add_mul, one_mul, inv_mul_cancel₀ dn, add_comm 1 a, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

def kernel (a : K) := a/(1+a) + a^4/(1+a^4)

theorem expand_kernel (a : K) (ne : a ≠ 1) : kernel a = row 4 0 (1+a) := by
  have ne4 : a^4 ≠ 1 := by
    intro h
    have hh : (1+a)^4 = 0 := by rw [fourth,h,CharTwo.add_self_eq_zero]
    exact ne (CharTwo.add_eq_zero.mp (pow_eq_zero hh)).symm
  rw [kernel, fraction a ne, fraction _ ne4, row, pow_zero, pow_one,
    ← fourth, inv_pow, add_add_add_comm, CharTwo.add_self_eq_zero,zero_add]

omit [CharP K 2] in
theorem trace_full (om : Odd M) (j : ℕ) :
    ∑ t ∈ primitiveRoots M K, t^(4*j) * kernel t = T K M j + T K M (4*j) := by
  simp only [kernel, mul_add, sum_add_distrib]
  rw [scale K om j (show 4 = 2^2 from rfl), add_comm]
  congr 1
  simpa only [pow_one, one_mul] using scale K om (4*j) (show 1 = 2^0 from rfl)

theorem descend_row (hx : IsPrimitiveRoot x N) (hw : IsPrimitiveRoot w D)
    (hn : 1 < N) (od : Odd D) (sf : Squarefree D) (cop : N.Coprime D) :
    ∑ y ∈ primitiveRoots D K, kernel (x*y) = response D 4 0 x := by
  have eq := LiftDescent.descend hx hw hn od sf cop
  have ex (y : K) (hy : y ∈ primitiveRoots D K) : x*y ≠ 1 := by
    intro hit
    have hx' := hx.pow_of_coprime D cop.symm
    apply hx'.ne_one hn
    have e := congrArg (fun t : K => t^D) hit
    simpa only [mul_pow, (isPrimitiveRoot_of_mem_primitiveRoots hy).pow_eq_one,
      mul_one,one_pow] using e
  refine (sum_congr rfl (fun y hy => expand_kernel _ (ex y hy))).trans ?_
  simp only [row, pow_zero,pow_one,response,sum_add_distrib]
  have eq4 := congrArg (fun t : K => t^(2^2)) eq
  simp only [sum_pow_char_pow] at eq4
  exact congrArg₂ (· + ·) eq eq4

theorem descend_sum (hz : IsPrimitiveRoot z (N*D)) (hn : 1 < N) (od : Odd D)
    (sf : Squarefree D) (cop : N.Coprime D) (j : ℕ) :
    ∑ x ∈ primitiveRoots N K, response D 4 0 x * x^(4*D*j) =
    ∑ t ∈ primitiveRoots (N*D) K, t^(4*(D*j)) * kernel t := by
  have hw : IsPrimitiveRoot (z^N) D := hz.pow (Nat.mul_pos (by omega) od.pos) rfl
  rw [LiftProduct.decompose hz (by omega) od.pos cop]
  apply sum_congr rfl
  intro t ht
  rw [← descend_row (isPrimitiveRoot_of_mem_primitiveRoots ht) hw hn od sf cop, sum_mul]
  apply sum_congr rfl
  intro y hy
  have eq : y^(4*(D*j)) = 1 := by
    rw [mul_left_comm, pow_mul, (isPrimitiveRoot_of_mem_primitiveRoots hy).pow_eq_one,
        one_pow]
  rw [mul_pow,eq,mul_one, mul_assoc 4, mul_comm]

variable [NeZero N]

noncomputable def vector (N D : ℕ) [NeZero N] (x : K) (i : ZMod N) : K :=
  if IsUnit i then response D 4 0 (ch x i) else 0

omit [CharP K 2] in
theorem indexed_sum (hx : IsPrimitiveRoot x N)
    (j : ℕ) (l : ZMod N) (eq : (↑j : ZMod N) = l) :
    fourier x (vector N D x) l =
      ∑ t ∈ primitiveRoots N K, response D 4 0 t * t^j := by
  rw [fourier, LiftProduct.indexed hx]
  apply sum_congr rfl
  intro i _
  simp only [vector, ite_mul, zero_mul, ch]
  split
  · rw [← eq, ← pow_mul, mul_comm i.val j]
    have ident : ((↑j:ZMod N)*i).val = j*i.val % N := by
      conv_lhs => arg 1; rhs; rw [← ZMod.natCast_zmod_val i]
      rw [← Nat.cast_mul, ZMod.val_natCast]
    rw [ident]
    have h : x^(j*i.val % N) = x^(j*i.val) := by
      simpa only [← hx.eq_orderOf] using pow_mod_orderOf x (j*i.val)
    rw [h]
  · rfl

theorem to_test (hz : IsPrimitiveRoot z (N*D)) (hn : 1 < N) (on : Odd N)
    (od : Odd D) (sf : Squarefree D) (cop : N.Coprime D)
    (raw : Raw K (N*D) D N) : OddTest K N D := by
  have pos := Nat.mul_pos on.pos od.pos
  have hx : IsPrimitiveRoot (z^D) N := hz.pow pos (mul_comm N D)
  have hw : IsPrimitiveRoot (z^N) D := hz.pow pos rfl
  refine ⟨_,_,4,0,vector N D (z^D),hx,hw,Or.inr rfl,?_,?_,?_⟩
  · intro y hy; simp [vector, hy]
  · intro y hy; simp [vector, hy]
  have h4 : Nat.Coprime 4 N := (Nat.coprime_two_left.mpr on).pow_left 2
  have u := (ZMod.isUnit_iff_coprime (4*D) N).mpr (h4.mul_left cop.symm)
  have all (l : ZMod N) (hl : IsUnit l) :
      fourier (z^D) (vector N D (z^D)) l =
       T K (N*D) D + T K (N*D) (4*D) := by
    let y := (↑(u.unit⁻¹) : ZMod N) * l
    have cy : y.val.Coprime N := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact (u.unit⁻¹).isUnit.mul hl
    have e : (↑(4*D*y.val) : ZMod N) = l := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      unfold y
      rw [← mul_assoc, show (↑(4*D:ℕ):ZMod N)*↑(u.unit⁻¹) = 1 from u.unit.mul_inv,
        one_mul]
    rw [indexed_sum hx _ _ e, descend_sum hz hn od sf cop, trace_full (on.mul od),
      OddRaw.four_of_odd (on.mul od) on raw cy]
  exact fun j l hj hl => (all j hj).trans (all l hl).symm

#print axioms trace_full
#print axioms descend_row
#print axioms descend_sum
#print axioms indexed_sum
#print axioms to_test
end FirstPrimes.RawDescent
