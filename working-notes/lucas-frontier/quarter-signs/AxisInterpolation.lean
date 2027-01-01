module
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Denominators
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Grid
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.TaylorCoefficients
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Localization

/- A common one-variable encoding of *all* integral labels. Use the
   integer jet matrix in an integral basis. Its adjugate is linear
   over the integers before specializing any replacement prime. -/
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField MvPolynomial Encoding OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix
variable {K : Type} [Field K] [NumberField K] {s m : ℕ}

private abbrev Poly := MvPolynomial (Fin 1) ℤ

omit [NumberField K] in
private lemma cancelAnchor (hs : 0 < s) (b : Fin 1 → 𝓞 K) (c : ℤ)
    (hc : b 0 + c ≠ 0) (p q : Poly)
    (h : jetAt s b ((X 0 + C c) * p) = jetAt s b ((X 0 + C c) * q)) :
    jetAt s b p = jetAt s b q := by
  let f := algebraMap (𝓞 K) K
  let a := f ∘ b
  have ha : a 0 + c ≠ 0 := by
    intro hh
    apply hc
    apply RingOfIntegers.ext
    change f (b 0 + c) = f 0
    rw [map_add, map_intCast, map_zero]
    exact hh
  have ux : IsUnit (trunc s (expandAt a (X 0 + C c))) := by
    let B := expandAt a (X 0 + C c)
    let w : MvPolynomial (Fin 1) K := C (a 0 + (c : K))⁻¹
    have z : constantCoeff (1 - B * w) = 0 := by
      simp only [B, w, expandAt_apply, map_sub, map_one, map_mul, map_add, map_X, map_C,
        translate_X, translate_C, constantCoeff_X, constantCoeff_C, add_zero,
        Int.coe_castRingHom]
      rw [mul_inv_cancel₀ ha, sub_self]
    have n : IsNilpotent (1 - trunc s B * trunc s w) := by
      refine ⟨s, ?_⟩
      simpa only [map_pow, map_sub, map_one, map_mul] using trunc_pow z s
    have unit := n.isUnit_one_sub
    rw [sub_sub_cancel] at unit
    exact isUnit_of_mul_isUnit_left unit
  have ht : trunc s (expandAt b ((X 0 + C c) * p)) =
      trunc s (expandAt b ((X 0 + C c) * q)) := (trunc_eq_iff hs ..).mpr h
  have ht' := trunc_rename_map f id ht
  simp only [rename_id, AlgHom.id_apply, map_expandAt, map_mul] at ht'
  have ht'' := ux.mul_left_cancel ht'
  rw [trunc_eq_iff hs] at ht''
  funext α
  apply RingOfIntegers.ext
  have hα := congrFun ht'' α
  simp only [jetAt_apply, coeffVec_apply, ← map_expandAt, coeff_map] at hα ⊢
  exact hα

private abbrev Axes (K : Type) [Field K] [NumberField K] (s : ℕ) :=
  Fin (Module.finrank ℚ K) × Mon (Fin 1) (s - 1)

private lemma cramerJets (hs : 0 < s) (b : Fin 1 → 𝓞 K) (c : ℤ)
    (hc : b 0 + c ≠ 0)
    (q : Axes K s → Mon (Fin 1) m)
    (hq : Function.Injective (fun x => jetAt s b (sparse q x))) :
    ∃ (d : ℤ) (g : 𝓞 K →+ Poly), d ≠ 0 ∧
      ∀ y, (g y).totalDegree ≤ m ∧
        trunc s (expandAt b ((X 0 + C c) * g y)) = trunc s (C ((d : 𝓞 K) * y)) := by
  classical
  let e := ((Module.finBasis ℤ (𝓞 K)).reindex
    (finCongr (RingOfIntegers.rank K))).equivFun
  let coord : (Mon (Fin 1) (s-1) → 𝓞 K) →+ (Axes K s → ℤ) :=
    { toFun := fun w a => e (w a.2) a.1
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have inj : Function.Injective coord := by
    intro u v h
    funext α
    apply e.injective
    funext i
    exact congrFun h (i,α)
  let sp : (Axes K s → ℤ) →+ Poly :=
    { toFun := sparse q
      map_zero' := by simp [sparse]
      map_add' := by intros; simp [sparse, Finset.sum_add_distrib] }
  let lhs := (coord.comp (jetAt s b)).comp ((AddMonoidHom.mulLeft (X 0 + C c)).comp sp)
  let rhs : 𝓞 K →+ (Axes K s → ℤ) :=
    coord.comp ((coeffVec (s-1)).toAddMonoidHom.comp C.toAddMonoidHom)
  let A := LinearMap.toMatrix' lhs.toIntLinearMap
  have act (v) : A *ᵥ v = lhs v := LinearMap.toMatrix'_mulVec _ _
  have ne : A.det ≠ 0 := by
    intro z
    obtain ⟨v,hv,van⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    rw [act, ← map_zero lhs] at van
    exact hv (hq (cancelAnchor hs b c hc _ _ (inj van)))
  let g := sp.comp (A.cramer.toAddMonoidHom.comp rhs)
  refine ⟨A.det, g, ne, fun y => ⟨deg_sparse q _, ?_⟩⟩
  rw [trunc_eq_iff hs]
  apply inj
  change lhs (A.cramer (rhs y)) = _
  rw [← act, Matrix.mulVec_cramer]
  change A.det • coord (coeffVec _ (C y)) = _
  rw [← map_zsmul, ← map_zsmul, ← map_zsmul, zsmul_eq_mul]

private def dilate (d c : ℤ) :=
  bind₁ (fun i : Fin 1 => C d * (X i : Poly) - C c)

omit [NumberField K] in
private lemma bridge {R : Type} [CommRing R] (φ : 𝓞 K →+* R)
    (b : Fin 1 → 𝓞 K) (c d : ℤ) (t : Fin 1 → R)
    (ht : ∀ i, (d:R) * t i = φ (b i) + c)
    (p : Poly) (y : 𝓞 K)
    (jet : trunc s (expandAt b ((X 0 + C c) * p)) = trunc s (C ((d : 𝓞 K) * y)))
    (unit : IsUnit (d:R)) (hs : 0 < s) :
    Jet s (X 0 * dilate d c p) t (φ y) := by
  let ψ : MvPolynomial (Fin 1) (𝓞 K) →+* MvPolynomial (Fin 1) R :=
    (bind₁ (fun i => C (d:R) * X i)).toRingHom.comp (map φ)
  have ideals : idealOfVars (Fin 1) (𝓞 K) ^ s ≤ (idealOfVars (Fin 1) R ^ s).comap ψ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ s
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change bind₁ _ (map φ (X i)) ∈ idealOfVars (Fin 1) R
    rw [map_X, bind₁_X_right]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))
  have comm : ψ.comp (expandAt b) = (expandAt t).comp (dilate d c).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int ..) fun i => ?_
    simp [ψ, expandAt_apply, dilate, mul_add]
    have e := congrArg (C : R →+* MvPolynomial (Fin 1) R) (ht i)
    simp only [map_mul, map_add, map_intCast] at e
    rw [e]
    ring
  have ht' : trunc s (ψ (expandAt b ((X 0 + C c) * p))) =
      trunc s (ψ (C ((d : 𝓞 K) * y))) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    exact Ideal.mem_comap.mp (ideals (Ideal.Quotient.eq.mp jet))
  have eq : ψ (C ((d:𝓞 K) * y)) = C (d:R) * C (φ y) := by simp [ψ]
  have dd : dilate d c ((X 0 + C c) * p) = C d * (X 0 * dilate d c p) := by
    simp only [dilate, map_mul, map_add, bind₁_X_right, bind₁_C_right, sub_add_cancel, mul_assoc]
  rw [eq, ← RingHom.comp_apply ψ (expandAt b), comm, RingHom.comp_apply] at ht'
  change trunc s (expandAt t (dilate d c ((X 0 + C c) * p))) = _ at ht'
  have hd : expandAt t (C d) = C (d:R) := by simp
  rw [dd, map_mul, hd, map_mul (trunc s), map_mul (trunc s)] at ht'
  apply hasse_of_trunc hs
  exact ((unit.map (C : R →+* MvPolynomial (Fin 1) R)).map (trunc s)).mul_left_cancel ht'

/-- Univariate common denominator and additive integral polynomial family.
    The same formula for all y works in any algebra in which d is invertible. -/
public theorem simultaneousJets (K : Type) [Field K] [NumberField K] (hs : 0 < s) :
    ∃ (d : ℤ) (x : 𝓞 K) (f : 𝓞 K →+ MvPolynomial (Fin 1) ℤ), d ≠ 0 ∧
      (∀ y, (f y).totalDegree ≤ s * (s * Module.finrank ℚ K) + s + 1) ∧
      ∀ (R : Type) [CommRing R] (φ : 𝓞 K →+* R), IsUnit (d:R) →
        ∀ t : R, (d:R) * t = φ x → ∀ y : 𝓞 K, Jet s (f y) (fun _ => t) (φ y) := by
  classical
  let n := Module.finrank ℚ K
  have card : n ≤ Fintype.card (Mon (Fin 1) n) := by simp [Mon.card]
  obtain ⟨b,_,σ,idx,hidx⟩ := generators K card
  obtain ⟨q,hq⟩ := injective_jet_sparse hidx hs
  let c := if b 0 = 0 then (1:ℤ) else 0
  have hc : b 0 + c ≠ 0 := by by_cases h : b 0 = 0 <;> simp [c,h]
  obtain ⟨d,g,hd,hg⟩ := cramerJets hs b c hc q hq
  let f := (AddMonoidHom.mulLeft (X 0 : Poly)).comp
    ((dilate d c).toAddMonoidHom.comp g)
  refine ⟨d,b 0+c,f,hd,fun y => ?_,fun R _ φ hu t ht y => ?_⟩
  · have deg : (dilate d c (g y)).totalDegree ≤ (g y).totalDegree := by
      apply le_trans (totalDegree_bind₁_le (n := 1) _ _)
      · simp
      intro i
      refine (totalDegree_sub ..).trans (max_le ?_ (by rw [totalDegree_C]; simp))
      exact (totalDegree_mul ..).trans (by rw [totalDegree_C]; simp)
    change (X 0 * dilate d c (g y)).totalDegree ≤ _
    exact (totalDegree_mul ..).trans (by rw [add_comm]; gcongr; exact deg.trans (hg y).1; simp)
  · apply bridge φ b c d (fun _ => t) _ (g y) y (hg y).2 hu hs
    intro i
    have : i = 0 := Subsingleton.elim _ _
    rw [this]
    simpa using ht

#print axioms simultaneousJets
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

