import FirstPrimes.PowerBasis
import Mathlib.NumberTheory.Cyclotomic.Rat
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace FirstPrimes.TraceDegree
open Polynomial IntermediateField Matrix FirstPrimes.PowerBasis
open scoped IntermediateField ComplexConjugate
variable {m k : ℕ} {ζ η : ℂ}

theorem inv (hm : 0<m) (h : IsPrimitiveRoot ζ m) : ζ^(m-1) = ζ⁻¹ := by
  apply mul_right_cancel₀ (h.ne_zero hm.ne')
  rw [← pow_succ,Nat.sub_add_cancel hm,h.pow_eq_one,inv_mul_cancel₀ (h.ne_zero hm.ne')]

theorem transport (hm : 0<m) (h : IsPrimitiveRoot ζ m) (g : IsPrimitiveRoot η m)
    {p : ℤ[X]} (e : aeval (ζ+ζ⁻¹) p = 0) : aeval (η+η⁻¹) p = 0 := by
  let f := p.comp (X + X^(m-1))
  have a : aeval ζ f = 0 := by simp [f,aeval_comp,inv hm h,e]
  have d := minpoly.isIntegrallyClosed_dvd (h.isIntegral hm) a
  rw [← cyclotomic_eq_minpoly h hm,cyclotomic_eq_minpoly g hm] at d
  obtain ⟨l,hl⟩ := d
  have b : aeval η f = 0 := by rw [hl,map_mul,minpoly.aeval,zero_mul]
  simpa [f,aeval_comp,inv hm g] using b

theorem bound (hm : 2<m) (h : IsPrimitiveRoot ζ m) (cj : conj ζ = ζ⁻¹)
    (x : ℝ) (hx : (x:ℂ) = ζ+ζ⁻¹) :
    2 * (minpoly ℤ (ζ+ζ⁻¹)).natDegree ≤ m.totient := by
  have mp : 0<m := by omega
  haveI : NeZero m := ⟨mp.ne'⟩
  have i := h.isIntegral mp
  have j : IsIntegral ℤ (ζ+ζ⁻¹) := i.add ((inv mp h) ▸ i.pow (m-1))
  have iq : IsIntegral ℚ ζ := i.tower_top
  have jq : IsIntegral ℚ (ζ+ζ⁻¹) := j.tower_top
  let E := ℚ⟮ζ⟯
  let K := ℚ⟮ζ+ζ⁻¹⟯
  haveI : FiniteDimensional ℚ E := adjoin.finiteDimensional iq
  have sub : K ≤ E := adjoin_simple_le_iff.mpr
    (E.add_mem (mem_adjoin_simple_self _ _) (E.inv_mem (mem_adjoin_simple_self _ _)))
  have ne : K ≠ E := by
    let r : ℝ →ₐ[ℚ] ℂ := ⟨Complex.ofRealHom,by intro a;simp⟩
    have real : K ≤ r.fieldRange := adjoin_simple_le_iff.mpr ⟨x,hx⟩
    intro eq
    rw [eq] at real
    obtain ⟨y,hy⟩ := real (show ζ ∈ E from mem_adjoin_simple_self _ _)
    change (y:ℂ)=ζ at hy
    have f : ζ = ζ⁻¹ := by rw [← cj,← hy,Complex.conj_ofReal]
    apply h.pow_ne_one_of_pos_of_lt (by decide : 2≠0) hm
    rw [sq];nth_rw 2 [f];exact mul_inv_cancel₀ (h.ne_zero mp.ne')
  have lt : Module.finrank ℚ K < Module.finrank ℚ E :=
    lt_of_not_ge (fun l => ne (eq_of_le_of_finrank_le sub l))
  have d := finrank_dvd_of_le_right sub
  have u : Module.finrank ℚ E = m.totient := by
    rw [show E = ℚ⟮ζ⟯ from rfl,adjoin.finrank iq,← h.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat mp),natDegree_cyclotomic]
  have v : Module.finrank ℚ K = (minpoly ℤ (ζ+ζ⁻¹)).natDegree := by
    rw [show K = ℚ⟮ζ+ζ⁻¹⟯ from rfl,adjoin.finrank jq,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ j,
      Polynomial.natDegree_map_eq_of_injective (by exact Int.cast_injective (α:=ℚ))]
  rw [← v,← u]
  have dv := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub d (dvd_refl _))
  omega

def companion (p : ℤ[X]) : Z (Idx k) := of fun i j =>
  if j.val = k then -p.coeff i.val else if i.val = j.val+1 then 1 else 0

theorem lastCol (p : ℤ[X]) (hp : p.Monic) (hd : p.natDegree = k+1) (x : ℝ)
    (hx : aeval x p = 0) : ∑ i : Idx k, x ^ i.val * ↑(-p.coeff i.val) = x * x^k := by
  have a := congrArg (aeval x) p.as_sum_range_C_mul_X_pow
  rw [hx,map_sum,Finset.sum_range_succ,hp.coeff_natDegree,hd] at a
  simp only [map_mul,aeval_C,map_pow,aeval_X,algebraMap_int_eq,Int.coe_castRingHom,
    Int.cast_one,one_mul] at a
  rw [← Fin.sum_univ_eq_sum_range] at a
  simp only [Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
  simp_rw [mul_comm (x ^ _)]
  rw [pow_succ'] at a
  exact neg_eq_of_add_eq_zero_right a.symm

theorem model (hm : 2<m) (θ : Idx k → ℝ) (inj : Function.Injective θ)
    (card : m.totient = 2*(k+1))
    (roots : ∀ i, ∃ z : ℂ, IsPrimitiveRoot z m ∧ conj z = z⁻¹ ∧ (θ i : ℂ) = z+z⁻¹) :
    ∃ T, Model θ T := by
  obtain ⟨ζ,h,cj,hx⟩ := roots 0
  have mp : 0<m := by omega
  let f := minpoly ℤ (ζ+ζ⁻¹)
  have i := h.isIntegral mp
  have j : IsIntegral ℤ (ζ+ζ⁻¹) := i.add ((inv mp h) ▸ i.pow (m-1))
  have l : 2*f.natDegree ≤ m.totient := bound hm h cj _ hx
  let p := f * X^(k+1-f.natDegree)
  have hp : p.Monic := (minpoly.monic j).mul (monic_X_pow _)
  have hd : p.natDegree = k+1 := by
    rw [show p = _ from rfl,natDegree_mul (minpoly.monic j).ne_zero (pow_ne_zero _ X_ne_zero),
      natDegree_X_pow]
    change f.natDegree + _ = _
    omega
  have rt (i : Idx k) : aeval (θ i) p = 0 := by
    obtain ⟨η,g,_,he⟩ := roots i
    have t := transport mp h g (p:=p) (by simp [p,f])
    rw [← he] at t
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero,← t]
    exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) _ _ |>.symm
  refine ⟨companion p,inj,?_⟩
  ext a b
  rw [diagonal_mul,mul_apply]
  by_cases hb : b.val=k
  · simpa [U,liftR,companion,hb] using lastCol p hp hd (θ a) (rt a)
  · let s : Idx k := ⟨b.val+1,by omega⟩
    rw [Finset.sum_eq_single s]
    · simp [U,liftR,companion,hb,s,pow_succ']
    · intro j _ hn
      have v : j.val ≠ b.val+1 := fun e => hn (Fin.ext e)
      simp [liftR,companion,hb,v]
    · simp

end FirstPrimes.TraceDegree
