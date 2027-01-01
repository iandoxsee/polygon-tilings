module
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Grid
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Grid
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition

/- Strengthen the order of quantifiers in Central/Grid.lean at openai/math
   a2bbc6fd79ca59f967fa6599169d1e688ca75185 (Apache-2.0).
   At any node one transport matrix works for every label. -/
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open MvPolynomial OAI.NumberTheory.ABC.Decoder AlgebraicTransport NumberField

private theorem turn {r m M : ℕ} (j : Node r m) :
    ∃ e : Equiv.Perm (Color r m M), ∀ (f : MvPolynomial (Fin r) ℤ) c, c j ≠ Fin.last M →
      paint f (e c) = paint f c + translate (- point ℤ j) f := by
  let e : Equiv.Perm (Color r m M) :=
    Equiv.piCongrRight fun k ↦ if k = j then finRotate _ else Equiv.refl _
  refine ⟨e, fun f c h ↦ ?_⟩
  have val (k) : (e c k).val = (c k).val + if k = j then 1 else 0 := by
    by_cases hk : k = j <;> simp only [e, Equiv.piCongrRight_apply, Pi.map]
    · subst k
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact coe_finRotate_of_ne_last h
    · simp [hk]
  simp only [paint, val, add_smul, Finset.sum_add_distrib]
  simp [ite_smul]

public theorem commonTurn {s r m d M : ℕ} [NeZero s] [NeZero d]
    {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R]
    (J : JetIndex s r d) (j : Node r m) (P : Family d s)
    {δ : ℝ} (h : 1 ≤ δ * (M+1 : ℝ)) :
    ∃ A, ∀ (f : MvPolynomial (Fin r) ℤ) (a : Fin r → R) (y : R), Jet s f a y →
      Good K P (fun c : Color r m M => J.motion (paint f c) (a + point R j))
        (fun c => central d y * J.motion (paint f c) (a + point R j)) A 0 δ := by
  classical
  obtain ⟨e, he⟩ := turn (M := M) j
  refine ⟨(1 : Matrix (Color r m M) _ (𝓞 K)).submatrix (Equiv.refl _) e.symm, ?_⟩
  intro f a y jet
  let x (c : Color r m M) := J.motion (paint f c) (a + point R j)
  let z (c : Color r m M) := central d y * x c
  have good : Good K P (x ∘ e) z 1 0 δ := by
    apply Good.one
    refine le_trans (Nat.cast_le.mpr ?_) (wraparound j h)
    refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
    intro c hne
    by_contra hc
    dsimp only [x, z, Function.comp_apply] at hne
    rw [he f c hc, J.motion_add _ _ (jet.translate j), central_comm] at hne
    exact hne rfl
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, Equiv.coe_refl]
    using good.reindex e.symm (Equiv.refl _)

#print axioms commonTurn
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
