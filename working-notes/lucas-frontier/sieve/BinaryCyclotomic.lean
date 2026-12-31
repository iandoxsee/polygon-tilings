import CyclicCoordinates
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! The odd part of the cyclic coordinates, realized as the actual
cyclotomic quotient over the binary field. The trace pairing is perfect
by projecting the traces against all powers of a primitive root.

Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.BinaryCyclotomic
open Polynomial Finset CyclicCoordinates
noncomputable section

abbrev Base (M : ℕ) := AdjoinRoot (cyclotomic M (ZMod 2))
def T (M : ℕ) : Base M := AdjoinRoot.root _

variable {M e : ℕ} {K : Type} [Field K] [CharP K 2] {z : K}

instance baseFinite : Finite (Base M) :=
  Finite.of_injective _ (AdjoinRoot.powerBasisAux'
    (cyclotomic.monic M (ZMod 2))).equivFun.injective

theorem baseCard (M : ℕ) : Nat.card (Base M) = 2^M.totient := by
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux'
    (cyclotomic.monic M (ZMod 2))).equivFun.toEquiv,Nat.card_fun,Nat.card_zmod,
    Nat.card_fin,natDegree_cyclotomic]

theorem ringCard (M e : ℕ) [NeZero e] :
    Nat.card (RingE (Base M) e) = 2^(e*M.totient) := by
  change Nat.card (ZMod e →₀ Base M) = _
  rw [Nat.card_congr Finsupp.equivFunOnFinite,Nat.card_fun,Nat.card_zmod,
    baseCard,← pow_mul,mul_comm]

variable [NeZero M]

instance baseNontrivial : Nontrivial (Base M) := by
  letI := Fintype.ofFinite (Base M)
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [← Nat.card_eq_fintype_card]
  rw [baseCard]
  exact one_lt_pow₀ (by decide) (Nat.totient_pos.mpr (NeZero.pos M)).ne'

instance baseChar : CharP (Base M) 2 :=
  charP_of_injective_ringHom (AdjoinRoot.of (cyclotomic M (ZMod 2))).injective 2

def embed (K : Type) [Field K] [CharP K 2] := ZMod.castHom (dvd_refl 2) K

def ev (t : K) (ht : t ∈ primitiveRoots M K) : Base M →+* K :=
  AdjoinRoot.lift (embed K) t (by
    rw [eval₂_eq_eval_map,map_cyclotomic]
    exact IsPrimitiveRoot.isRoot_cyclotomic (NeZero.pos M)
      (isPrimitiveRoot_of_mem_primitiveRoots ht))

theorem ev_T (t : K) (ht : t ∈ primitiveRoots M K) : ev t ht (T M) = t :=
  AdjoinRoot.lift_root _

theorem separate (hz : IsPrimitiveRoot z M) (x : Base M)
    (h : ∀ t ht, ev (K:=K) t ht x = 0) : x = 0 := by
  let p := cyclotomic M (ZMod 2)
  let m := cyclotomic.monic M (ZMod 2)
  let f := AdjoinRoot.modByMonicHom m x
  have eq : AdjoinRoot.mk p f = x := AdjoinRoot.mk_leftInverse m x
  have vanish (t : ↥(primitiveRoots M K)) : (f.map (embed K)).eval t.val = 0 := by
    have a := h t.val t.property
    rw [← eq, ev,AdjoinRoot.lift_mk] at a
    rw [eval_map]
    exact a
  have low : f.degree < p.degree := by
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective x
    exact degree_modByMonic_lt q m
  by_cases hf : f = 0
  · rw [← eq,hf,map_zero]
  have lt : (f.map (embed K)).natDegree < Fintype.card ↥(primitiveRoots M K) := by
    rw [Fintype.card_coe,hz.card_primitiveRoots,← natDegree_cyclotomic M (ZMod 2)]
    exact lt_of_le_of_lt natDegree_map_le (natDegree_lt_natDegree hf low)
  have zero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f:=fun t : ↥(primitiveRoots M K) => t.val) Subtype.val_injective vanish lt
  exact absurd ((Polynomial.map_injective _ (embed K).injective)
    (zero.trans (Polynomial.map_zero _).symm)) hf

omit [NeZero M] in
theorem ext {A : Type} [CommRing A] (u v : Base M →+* A)
    (h : u (T M) = v (T M)) : u = v := by
  have eq := RingHom.ext_zmod (u.comp (AdjoinRoot.of _)) (v.comp (AdjoinRoot.of _))
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,
      map_mul,map_mul,map_pow,map_pow]
    change u (AdjoinRoot.of _ a) * (u (T M))^i = v (AdjoinRoot.of _ a) * (v (T M))^i
    rw [h,show u (AdjoinRoot.of _ a) = v (AdjoinRoot.of _ a) from DFunLike.congr_fun eq a]

theorem ev_sq (t : K) (ht : t ∈ primitiveRoots M K)
    (ht' : t^2 ∈ primitiveRoots M K) (x : Base M) :
    ev (t^2) ht' x = ev t ht x ^ 2 := by
  let F : K →+* K :=
    { toFun := fun y => y^2
      map_zero' := by simp
      map_one' := by simp
      map_add' := CharTwo.add_sq
      map_mul' := fun a b => mul_pow a b 2 }
  have h : ev (t^2) ht' = F.comp (ev t ht) := by
    apply ext
    rw [ev_T,RingHom.comp_apply,ev_T]
    rfl
  rw [h]; rfl

def sum (K : Type) [Field K] [CharP K 2] (x : Base M) : K :=
  ∑ t ∈ (primitiveRoots M K).attach, ev t.1 t.2 x

open scoped Classical

def val (x : Base M) (t : K) : K :=
  if ht : t ∈ primitiveRoots M K then ev t ht x else 0

theorem sum_val (x : Base M) : sum K x = ∑ t ∈ primitiveRoots M K, val x t := by
  rw [sum,← Finset.sum_attach (primitiveRoots M K) (val x)]
  apply sum_congr rfl
  intro t _
  rw [val,dif_pos t.2]

theorem sum_frob (om : Odd M) (x : Base M) : sum K (x^2) = sum K x := by
  rw [sum_val,sum_val,← OddRaw.square_perm om (val x)]
  apply sum_congr rfl
  intro t ht
  have hs := (mem_primitiveRoots om.pos).mpr
    ((isPrimitiveRoot_of_mem_primitiveRoots ht).pow_of_coprime 2 (Nat.coprime_two_left.mpr om))
  rw [val,val,dif_pos ht,dif_pos hs,ev_sq _ ht,map_pow]

theorem sum_sq (om : Odd M) (x : Base M) : (sum K x)^2 = sum K x := by
  refine Eq.trans ?_ (sum_frob om x)
  simp only [sum,CharTwo.sum_sq,map_pow]

def bit (K : Type) [Field K] [CharP K 2] (x : Base M) : ZMod 2 :=
  if sum K x = 0 then 0 else 1

theorem bit_sum (om : Odd M) (x : Base M) : embed K (bit K x) = sum K x := by
  unfold bit
  split
  · rename_i h
    rw [map_zero,h]
  · rename_i h
    rw [map_one]
    exact (mul_left_cancel₀ h (by rw [mul_one,← pow_two,sum_sq om] : sum K x * 1 =
      sum K x * sum K x))

def trace (K : Type) [Field K] [CharP K 2] (om : Odd M) : Base M →+ ZMod 2 where
  toFun := bit K
  map_zero' := by
    apply (embed K).injective
    rw [bit_sum om,map_zero]
    simp [sum]
  map_add' x y := by
    apply (embed K).injective
    rw [bit_sum om,map_add,bit_sum om,bit_sum om]
    simp only [sum,map_add,sum_add_distrib]

theorem perfect (hz : IsPrimitiveRoot z M) (om : Odd M) (hm : 1 < M)
    (x : Base M) (h : ∀ d, trace K om (x*d) = 0) : x = 0 := by
  apply separate hz x
  intro t ht
  have zero (j : ℕ) : ∑ u ∈ primitiveRoots M K, val x u * u^j = 0 := by
    have q := congrArg (embed K) (h ((T M)^j))
    change embed K (bit K _) = embed K 0 at q
    rw [bit_sum om,map_zero,sum_val] at q
    refine Eq.trans ?_ q
    apply sum_congr rfl
    intro u hu
    rw [val,val,dif_pos hu,dif_pos hu,map_mul,map_pow,ev_T]
  have q := LargeTwo.probe_primitive (isPrimitiveRoot_of_mem_primitiveRoots ht) hm (val x)
  simp only [zero,LargeTwo.probe,zero_div,sum_const_zero] at q
  have v := (mul_eq_zero.mp q.symm).resolve_left (LargeTwo.card_ne K om)
  simpa only [val,dif_pos ht] using v

theorem square_inj (hz : IsPrimitiveRoot z M) (x y : Base M) (eq : x^2 = y^2) :
    x = y := by
  apply sub_eq_zero.mp
  apply separate hz
  intro t ht
  have h := congrArg (ev t ht) eq
  rw [map_pow,map_pow,sq_eq_sq_iff_eq_or_eq_neg,CharTwo.neg_eq,or_self] at h
  rw [map_sub,h,sub_self]

def traceData (hz : IsPrimitiveRoot z M) (om : Odd M) (hm : 1 < M) : TraceData (Base M) where
  tr := trace K om
  perfect := perfect hz om hm
  frob x := by
    change bit K (x^2) = bit K x
    rw [bit,bit,sum_frob om]
  surj := Finite.surjective_of_injective (f:=fun a : Base M => a^2)
    (fun _ _ => square_inj hz _ _)
  inj := square_inj hz

def splitting (hz : IsPrimitiveRoot z M) (om : Odd M) (hm : 1 < M) :
    Splitting (traceData hz om hm) K M where
  T := T M
  ev := ev
  root := ev_T
  trace x := bit_sum om x

theorem T_power (hz : IsPrimitiveRoot z M) : (T M)^M = 1 := by
  apply sub_eq_zero.mp
  apply separate hz
  intro t ht
  rw [map_sub,map_pow,map_one,ev_T,(isPrimitiveRoot_of_mem_primitiveRoots ht).pow_eq_one,sub_self]

theorem coeff_map (t : K) (ht : t ∈ primitiveRoots M K) :
    (ev t ht).comp (AdjoinRoot.of _) = embed K := RingHom.ext_zmod _ _

theorem eval_T (hz : IsPrimitiveRoot z M) {d : ℕ} (cop : d.Coprime M) :
    (cyclotomic M (ZMod 2)).eval₂ (AdjoinRoot.of _) (T M ^ d) = 0 := by
  apply separate hz
  intro t ht
  rw [hom_eval₂,coeff_map,map_pow,ev_T,eval₂_eq_eval_map,map_cyclotomic]
  exact IsPrimitiveRoot.isRoot_cyclotomic (NeZero.pos M)
    ((isPrimitiveRoot_of_mem_primitiveRoots ht).pow_of_coprime d cop)

theorem cop (M : ℕ) [NeZero M] : (M-1).Coprime M := by
  have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (M-1))
  rwa [Nat.sub_add_cancel (NeZero.pos M)] at h

def conj (hz : IsPrimitiveRoot z M) : Base M →+* Base M :=
  AdjoinRoot.lift (AdjoinRoot.of _) (T M ^ (M-1)) (eval_T hz (cop M))

theorem conj_T (hz : IsPrimitiveRoot z M) : conj hz (T M) = T M ^ (M-1) :=
  AdjoinRoot.lift_root _

theorem conj_inv (hz : IsPrimitiveRoot z M) : conj hz (T M) * T M = 1 := by
  rw [conj_T,← pow_succ,Nat.sub_add_cancel (NeZero.pos M),T_power hz]

omit [CharP K 2] in
theorem inv_mem {t : K} (ht : t ∈ primitiveRoots M K) :
    t⁻¹ ∈ primitiveRoots M K :=
  (mem_primitiveRoots (NeZero.pos M)).mpr (isPrimitiveRoot_of_mem_primitiveRoots ht).inv

theorem ev_conj (hz : IsPrimitiveRoot z M) (t : K) (ht : t ∈ primitiveRoots M K)
    (x : Base M) : ev t ht (conj hz x) = ev t⁻¹ (inv_mem ht) x := by
  have eq : (ev t ht).comp (conj hz) = ev t⁻¹ (inv_mem ht) := by
    apply ext
    rw [RingHom.comp_apply,ev_T]
    apply mul_right_cancel₀ ((isPrimitiveRoot_of_mem_primitiveRoots ht).ne_zero (NeZero.ne M))
    rw [inv_mul_cancel₀ ((isPrimitiveRoot_of_mem_primitiveRoots ht).ne_zero (NeZero.ne M))]
    exact (show ev t ht (conj hz (T M)) * t = 1 by
      have h := congrArg (ev t ht) (conj_inv hz)
      rwa [map_mul,ev_T,map_one] at h)
  exact DFunLike.congr_fun eq x

theorem trace_conj (hz : IsPrimitiveRoot z M) (om : Odd M) (x : Base M) :
    trace K om (conj hz x) = trace K om x := by
  apply (embed K).injective
  change embed K (bit K _) = embed K (bit K _)
  rw [bit_sum om,bit_sum om,sum_val,sum_val]
  refine sum_nbij' Inv.inv Inv.inv (fun _ => inv_mem) (fun _ => inv_mem)
    (fun t _ => inv_inv t) (fun t _ => inv_inv t) ?_
  intro t ht
  rw [val,val,dif_pos ht,dif_pos (inv_mem ht),ev_conj hz]

#print axioms ringCard
#print axioms traceData
#print axioms splitting
#print axioms trace_conj
end
end FirstPrimes.BinaryCyclotomic
