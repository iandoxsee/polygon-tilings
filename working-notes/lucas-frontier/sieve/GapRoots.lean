import GapEnergy

/-! Passing from a condition on all complex roots to a factorization
with repetitions. No choice of their ordering is an input. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace FirstPrimes.HeightGap

theorem index_roots (P : ℂ[X]) {d : ℕ} (hd : P.natDegree = d) (hp : P ≠ 0) :
    ∃ x : Fin d → ℂ, (∀ i, P.eval (x i) = 0) ∧
      Polynomial.C P.leadingCoeff * ∏ i, (X-Polynomial.C (x i)) = P := by
  have hc := splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have hl : P.roots.toList.length = d := by simp [hc,hd]
  subst d
  let l := P.roots.toList
  let e : Fin l.length ≃ Fin P.natDegree := finCongr hl
  let x := fun i => l.get (e.symm i)
  refine ⟨x,?_,?_⟩
  · intro i
    exact IsRoot.def.mp ((mem_roots hp).mp (Multiset.mem_toList.mp (List.get_mem l _)))
  let f : ℂ → ℂ[X] := fun a => X-Polynomial.C a
  have he : (P.roots.map f).prod = ∏ i, f (x i) := by
    have h₁ : (P.roots.map f).prod = (l.map f).prod := by
      unfold l
      rw [← Multiset.prod_coe, ← Multiset.map_coe,Multiset.coe_toList]
    rw [h₁]
    have h₂ : l.map f = List.ofFn (fun i => f (l.get i)) := by
      change l.map f = List.ofFn (f ∘ l.get)
      rw [← List.map_ofFn, List.ofFn_get]
    rw [h₂,List.prod_ofFn]
    exact Fintype.prod_equiv e _ _ (fun i => by simp [x])
  change Polynomial.C P.leadingCoeff * ∏ i, f (x i) = P
  rw [←he]
  exact C_leadingCoeff_mul_prod_multiset_X_sub_C hc

theorem linear_factor {x : ℂ} (hx : x ≠ 0) :
    (X:ℂ[X])-Polynomial.C x = Polynomial.C (-x)*(1-Polynomial.C x⁻¹*X) := by
  rw [mul_sub,mul_one,←mul_assoc,←map_mul,neg_mul,mul_inv_cancel₀ hx,map_neg,map_neg,map_one]
  ring

theorem complex_factors (P : ℂ[X]) {d : ℕ} (hd : P.natDegree = d) (hp : P.eval 0 ≠ 0)
    {R : ℝ} (hr : ∀ x : ℂ, P.eval x = 0 → ‖x⁻¹‖ ≤ R) :
    ∃ u : Fin d → ℂ, (∀ i, ‖u i‖ ≤ R) ∧
      P = Polynomial.C (P.eval 0) * ∏ i, (1-Polynomial.C (u i)*X) := by
  have hn : P ≠ 0 := by intro h;apply hp;rw [h,eval_zero]
  obtain ⟨x,hx,he⟩ := index_roots P hd hn
  have hne (i : Fin d) : x i ≠ 0 := by intro h;apply hp;simpa only [h] using hx i
  refine ⟨fun i => (x i)⁻¹,fun i => hr _ (hx i),?_⟩
  have hp' : P.eval 0 = P.leadingCoeff * ∏ i, -(x i) := by
    conv_lhs => rw [← he]
    simp [eval_mul,eval_prod]
  rw [hp',map_mul,map_prod]
  have hprod : (∏ i, (X-Polynomial.C (x i))) =
      ∏ i, (Polynomial.C (-(x i)) * (1-Polynomial.C (x i)⁻¹*X)) :=
    prod_congr rfl (fun i _ => linear_factor (hne i))
  rw [hprod,prod_mul_distrib,←mul_assoc] at he
  exact he.symm

theorem choose_factors {F : ℤ[X]} {d : ℕ} {m : ℤ} (hd : F.natDegree = d)
    (hm : F.coeff 0 = m) (hn : m ≠ 0) {R : ℝ}
    (hr : ∀ x : ℂ, ev x F = 0 → ‖x⁻¹‖ ≤ R) :
    ∃ u : Fin d → ℂ, (∀ i, ‖u i‖ ≤ R) ∧ Factors F m u := by
  let P := F.map (Int.castRingHom ℂ)
  have hd' : P.natDegree = d := (natDegree_map_eq_of_injective
    (f := Int.castRingHom ℂ) (Int.cast_injective (α := ℂ)) F).trans hd
  have hm' : P.eval 0 = (m:ℂ) := by
    rw [← coeff_zero_eq_eval_zero]
    unfold P
    rw [coeff_map,hm,Int.coe_castRingHom]
  have hn' : P.eval 0 ≠ 0 := hm' ▸ (Int.cast_ne_zero.mpr hn : (m:ℂ) ≠ 0)
  obtain ⟨u,hu,he⟩ := complex_factors P hd' hn' (fun x hx => hr x (by
    rw [ev,eval₂_eq_eval_map];exact hx))
  rw [hm'] at he
  exact ⟨u,hu,he⟩

end FirstPrimes.HeightGap
end
