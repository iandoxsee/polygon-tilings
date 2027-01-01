module
import all AxisInterpolation
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.SmallQuotient
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.SmallGenerators
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Grid
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/- Trace coordinates allow effective interpolation without bounding the
   coefficients of an integral basis. -/
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField MvPolynomial Encoding OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {K : Type} [Field K] [NumberField K] {s m : ℕ}

private lemma trcoords (K : Type) [Field K] [NumberField K] :
    ∃ e : 𝓞 K →+ (Fin (Module.finrank ℚ K) → ℤ), Function.Injective e ∧
      ∀ (z : 𝓞 K) (B : ℝ), (∀ v : InfinitePlace K, v (z:K) ≤ B) →
        ∀ i, ‖e z i‖ ≤ (Module.finrank ℚ K * (64 * rootDiscr K)) * B := by
  classical
  obtain ⟨ω,hω⟩ := OAI.NumberTheory.Transcendence.Exponential.RR.K.SpanCost.small_basis K
  let w : Fin (Module.finrank ℚ K) → 𝓞 K := fun i => ⟨ω i, (hω i).1⟩
  let e : 𝓞 K →+ (Fin (Module.finrank ℚ K) → ℤ) :=
    { toFun := fun z i => Algebra.trace ℤ (𝓞 K) (z * w i)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [add_mul] }
  have eq (z : 𝓞 K) (i) : (e z i : ℚ) = Algebra.traceForm ℚ K (z:K) (ω i) := by
    exact Algebra.coe_trace_int (z * w i)
  refine ⟨e,?_,?_⟩
  · intro x y h
    have q : Algebra.traceForm ℚ K (x:K) = Algebra.traceForm ℚ K (y:K) := by
      apply ω.ext
      intro i
      rw [← eq, ← eq,h]
    apply RingOfIntegers.ext
    apply sub_eq_zero.mp
    apply (traceForm_nondegenerate ℚ K).1
    intro b
    rw [map_sub, q, sub_self]
    rfl
  · intro z B hb i
    have sum : (e z i:ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ ((z:K) * ω i) := by
      rw [← trace_eq_sum_embeddings, ← Algebra.traceForm_apply, ← eq, map_intCast]
    rw [Int.norm_eq_abs, ← Complex.norm_intCast, sum]
    refine (norm_sum_le ..).trans ?_
    conv_rhs => rw [mul_assoc, ← AlgHom.card ℚ K ℂ, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro σ _
    let v := InfinitePlace.mk σ.toRingHom
    rw [map_mul, norm_mul, mul_comm]
    exact mul_le_mul ((hω i).2 v) (hb v) (norm_nonneg _)
      ((apply_nonneg v _).trans ((hω i).2 v))

private lemma det_est {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (w : ι → ℝ) (h : ∀ i j, ‖A i j‖ ≤ w j) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * ∏ i, w i := by
  rw [Matrix.det_apply', ← Fintype.card_perm, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le ..).trans <| Finset.sum_le_sum fun σ _ => ?_
  have one : ‖(↑(Equiv.Perm.sign σ) : ℤ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  simp only [Int.cast_id]
  rw [norm_mul, one, one_mul, norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h (σ i) i)

private lemma solve_bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (B : ℝ) (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * B ^ (Fintype.card ι) ∧
    ∀ (v : ι → ℤ) (Y : ℝ), (∀ i, ‖v i‖ ≤ B * Y) →
      ∀ j, ‖A.cramer v j‖ ≤ ((Fintype.card ι).factorial * B ^ (Fintype.card ι)) * Y := by
  constructor
  · simpa using det_est A (fun _ => B) h
  intro v Y hv j
  rw [Matrix.cramer_apply]
  let f := fun t => B * (if t = j then Y else 1)
  have bound (i k) : ‖A.updateCol j v i k‖ ≤ f k := by
    rw [Matrix.updateCol_apply]
    by_cases e : k = j
    · simpa [f,e] using hv i
    simpa [f,e] using h i k
  have step := det_est _ f bound
  simpa only [f, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, 
    Finset.prod_ite_eq', Finset.mem_univ, ite_true, mul_assoc] using step

private lemma bound_sparse {ι : Type} [Fintype ι] (q : ι → Mon (Fin 1) m)
    (v : ι → ℤ) {B : ℝ} (h : ∀ j, ‖v j‖ ≤ B) :
    ‖sparse q v‖ ≤ Fintype.card ι * B := by
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  unfold sparse
  apply norm_sum_le_of_le
  intro j _
  rw [norm_monomial]
  exact h j

omit [NumberField K] in
private lemma bound_anchor {ι : Type} [Fintype ι] (q : ι → Mon (Fin 1) m)
    (v : ι → ℤ) (hv : ∀ j, ‖v j‖ ≤ 1)
    {c : ℤ} (hc : ‖c‖ ≤ 1) {b : Fin 1 → 𝓞 K} {U : ℝ}
    (hb : ∀ i, ∀ w : InfinitePlace K, w (b i:K) ≤ Real.exp U)
    (w : InfinitePlace K) (α : Multi 1) :
    w ((coeff α (expandAt b ((X 0 + C c) * sparse q v)) : 𝓞 K) : K) ≤
      (2 * Fintype.card ι) * (Real.exp U + 1)^(m+1) := by
  refine (coeff_bound _ _ w (fun i => hb i w)).trans ?_
  have a : ‖(X 0 : Poly) + C c‖ ≤ 2 :=
    (norm_add_le ..).trans (by rw [norm_X,norm_C]; linarith)
  have d : totalDegree ((X 0 : Poly) + C c) ≤ 1 :=
    (totalDegree_add ..).trans (by rw [totalDegree_C]; simp)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · refine (norm_mul_le ..).trans (mul_le_mul a ?_ (norm_nonneg _) (by norm_num))
    simpa using bound_sparse q v hv
  · refine pow_le_pow_right₀ (by linarith [Real.exp_pos U]) ?_
    exact (totalDegree_mul ..).trans (by rw [add_comm]; exact add_le_add (deg_sparse q v) d)

@[expose] public def jetBound (n m : ℕ) (U W : ℝ) : ℝ :=
  n.factorial * (W * (1 + (2 * n) * (Real.exp U + 1)^(m+1))) ^ n

set_option maxHeartbeats 900000 in
private lemma boundedCramer (hs : 0 < s) (b : Fin 1 → 𝓞 K) (c : ℤ)
    (hc : b 0 + c ≠ 0)
    (q : Axes K s → Mon (Fin 1) m)
    (hq : Function.Injective (fun x => jetAt s b (sparse q x)))
    (one : ‖c‖ ≤ 1) {U W : ℝ} (hw : 0 ≤ W)
    (ht : Module.finrank ℚ K * (64 * rootDiscr K) ≤ W)
    (hb : ∀ i, ∀ w : InfinitePlace K, w (b i:K) ≤ Real.exp U) :
    ∃ (d : ℤ) (g : 𝓞 K →+ Poly), d ≠ 0 ∧
      ‖d‖ ≤ jetBound (Fintype.card (Axes K s)) m U W ∧
      ∀ y, (g y).totalDegree ≤ m ∧
        trunc s (expandAt b ((X 0 + C c) * g y)) = trunc s (C ((d : 𝓞 K) * y)) ∧
        ∀ Y : ℝ, 0 ≤ Y → (∀ v : InfinitePlace K, v (y:K) ≤ Y) →
          ‖g y‖ ≤ Fintype.card (Axes K s) * (jetBound (Fintype.card (Axes K s)) m U W * Y) := by
  classical
  obtain ⟨e,he,htr⟩ := trcoords K
  let coord : (Mon (Fin 1) (s-1) → 𝓞 K) →+ (Axes K s → ℤ) :=
    { toFun := fun w a => e (w a.2) a.1
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have inj : Function.Injective coord := by
    intro u v h
    funext α
    apply he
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
  let P := (2 * (Fintype.card (Axes K s) : ℝ)) * (Real.exp U + 1)^(m+1)
  let B := W * (1 + P)
  have hn : 0 ≤ P := by unfold P; positivity
  have bb (i j) : ‖A i j‖ ≤ B := by
    rw [show A = LinearMap.toMatrix' lhs.toIntLinearMap from rfl, LinearMap.toMatrix'_apply]
    have h1 (k : Axes K s) : ‖(Pi.single j 1 : Axes K s → ℤ) k‖ ≤ 1 := by
      by_cases h : k = j <;> simp [h]
    refine (htr _ P (fun w => bound_anchor q _ h1 one hb w i.2.val) i.1).trans ?_
    exact mul_le_mul ht (le_add_of_nonneg_left zero_le_one) hn hw
  obtain ⟨hd,sv⟩ := solve_bound A B bb
  refine ⟨A.det, g, ne,hd, fun y => ⟨deg_sparse q _, ?_, ?_⟩⟩
  · rw [trunc_eq_iff hs]
    apply inj
    change lhs (A.cramer (rhs y)) = _
    rw [← act, Matrix.mulVec_cramer]
    change A.det • coord (coeffVec _ (C y)) = _
    rw [← map_zsmul, ← map_zsmul, ← map_zsmul, zsmul_eq_mul]
  intro Y hy hy'
  apply bound_sparse q (A.cramer (rhs y))
  apply sv
  intro i
  change ‖e (coeff i.2.val (C y)) i.1‖ ≤ _
  have h : ∀ v : InfinitePlace K, v ((coeff i.2.val (C y) : 𝓞 K):K) ≤ Y := by
    intro v
    rw [coeff_C_apply]
    split
    · exact hy' v
    simpa using hy
  refine (htr _ Y h i.1).trans (mul_le_mul_of_nonneg_right (ht.trans ?_) hy)
  exact le_mul_of_one_le_right hw (le_add_of_nonneg_right hn)

private lemma dilate_norm {c d : ℤ} {L : ℝ} (hd : ‖d‖ ≤ L) (hc : ‖c‖ ≤ 1)
    (p : Poly) (hp : p.totalDegree ≤ m) :
    ‖X 0 * dilate d c p‖ ≤ ‖p‖ * (L + 1)^m := by
  refine (norm_mul_le ..).trans ?_
  rw [norm_X, one_mul]
  have one : 1 ≤ L + 1 := le_add_of_nonneg_left ((norm_nonneg d).trans hd)
  unfold dilate
  refine (norm_bind₁_le_pow one ?_ p).trans ?_
  · intro i
    refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le ..).trans (by rw [norm_C, norm_X, mul_one]; exact hd)
    rw [norm_C]
    exact hc
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one hp) (norm_nonneg _)

set_option maxHeartbeats 900000 in
/-- Explicit univariate simultaneous interpolation. The output depends
    linearly on y, including at primes dividing the common denominator.
    U bounds the generator's log house and W bounds the trace cost. -/
public theorem boundedJets (K : Type) [Field K] [NumberField K] (hs : 0 < s)
    {U W : ℝ} (hw : 0 ≤ W)
    (ht : Module.finrank ℚ K * (64 * rootDiscr K) ≤ W)
    (hu : W * (Module.finrank ℚ K:ℝ)^2 ≤ Real.exp U) :
    let N := Module.finrank ℚ K * s
    let M := s * (s * Module.finrank ℚ K) + s
    let L := jetBound N M U W
    ∃ (d : ℤ) (x : 𝓞 K) (f : 𝓞 K →+ MvPolynomial (Fin 1) ℤ), d ≠ 0 ∧
      ‖d‖ ≤ L ∧ (∀ v : InfinitePlace K, v (x:K) ≤ Real.exp U + 1) ∧
      (∀ y, (f y).totalDegree ≤ M + 1) ∧
      (∀ (y : 𝓞 K) (Y : ℝ), 0 ≤ Y → (∀ v : InfinitePlace K, v (y:K) ≤ Y) →
        ‖f y‖ ≤ N * (L * Y) * (L + 1)^M) ∧
      ∀ (R : Type) [CommRing R] (φ : 𝓞 K →+* R), IsUnit (d:R) →
        ∀ t : R, (d:R) * t = φ x → ∀ y : 𝓞 K, Jet s (f y) (fun _ => t) (φ y) := by
  classical
  intro N M L
  let n := Module.finrank ℚ K
  have card : n ≤ Fintype.card (Mon (Fin 1) n) := by simp [Mon.card]
  obtain ⟨b,hb,σ,idx,hidx⟩ := generators K card
  obtain ⟨q,hq⟩ := injective_jet_sparse hidx hs
  let c := if b 0 = 0 then (1:ℤ) else 0
  have hc : b 0 + c ≠ 0 := by by_cases h : b 0 = 0 <;> simp [c,h]
  have one : ‖c‖ ≤ 1 := by by_cases h : b 0 = 0 <;> simp [c,h]
  have gen (i) (v : InfinitePlace K) : v (b i:K) ≤ Real.exp U := by
    refine (hb i v).trans (le_trans ?_ hu)
    rw [← mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  obtain ⟨d,g,hd,bd,hg⟩ := boundedCramer hs b c hc q hq one hw ht gen
  have sz : Fintype.card (Axes K s) = N := by
    simp [Axes, Mon.card,N, Nat.sub_add_cancel hs]
  rw [sz] at bd hg
  let f := (AddMonoidHom.mulLeft (X 0 : Poly)).comp
    ((dilate d c).toAddMonoidHom.comp g)
  refine ⟨d,b 0+c,f,hd,bd,?_,fun y => ?_,?_,fun R _ φ hu t ht y => ?_⟩
  · intro v
    change v (algebraMap (𝓞 K) K (b 0 + c)) ≤ _
    rw [map_add, map_intCast]
    refine (map_add_le_add v.val ..).trans (add_le_add (gen 0 v) ?_)
    by_cases h : b 0 = 0 <;> simp [c,h]
  · have deg : (dilate d c (g y)).totalDegree ≤ (g y).totalDegree := by
      apply le_trans (totalDegree_bind₁_le (n := 1) _ _)
      · simp
      intro i
      refine (totalDegree_sub ..).trans (max_le ?_ (by rw [totalDegree_C]; simp))
      exact (totalDegree_mul ..).trans (by rw [totalDegree_C]; simp)
    change (X 0 * dilate d c (g y)).totalDegree ≤ _
    exact (totalDegree_mul ..).trans (by rw [add_comm]; gcongr; exact deg.trans (hg y).1; simp)
  · intro y Y pos hy
    exact (dilate_norm bd one (g y) (hg y).1).trans
      (mul_le_mul_of_nonneg_right ((hg y).2.2 Y pos hy)
        (pow_nonneg (add_nonneg ((norm_nonneg d).trans bd) zero_le_one) _))
  · apply bridge φ b c d (fun _ => t) _ (g y) y (hg y).2.1 hu hs
    intro i
    have : i = 0 := Subsingleton.elim _ _
    rw [this]
    simpa using ht

#print axioms boundedJets
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

