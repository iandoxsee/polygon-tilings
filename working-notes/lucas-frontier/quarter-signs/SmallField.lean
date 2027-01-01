import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.Linarith

open NumberField Module Submodule
noncomputable section
namespace Granville
variable {F : Type} [Field F] [CharZero F]
def products (a z : F) (m : ℕ) (i : Bool × Fin m) : F :=
  if i.1 then a*z^(i.2.val) else z^(i.2.val)

lemma span_pair {P Q : ℤ} {a z : F} {m : ℕ} (hm : 0 < m) (hz : z^m = 1)
    (ha : a^2 = P*a-Q) {x : F} (hx : x ∈ Algebra.adjoin ℚ ({a,z} : Set F)) :
    x ∈ Submodule.span ℚ (Set.range (products a z m)) := by
  let S := Submodule.span ℚ (Set.range (products a z m))
  have base (i : ℕ) : z^i ∈ S ∧ a*z^i ∈ S := by
    have eq : z^i = z^(i%m) := by
      calc
        _ = z^(i%m+m*(i/m)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add,pow_mul,hz,one_pow,mul_one]
    rw [eq]
    exact ⟨Submodule.subset_span ⟨(false,⟨_,Nat.mod_lt i hm⟩),rfl⟩,
      Submodule.subset_span ⟨(true,⟨_,Nat.mod_lt i hm⟩),rfl⟩⟩
  have stable (u : F) (h : u = a ∨ u = z) (y : F) (hy : y ∈ S) : u*y ∈ S := by
    induction hy using Submodule.span_induction with
    | zero => simp
    | add x y _ _ ih ig => rw [mul_add]; exact S.add_mem ih ig
    | smul r x _ ih => rw [mul_smul_comm]; exact S.smul_mem r ih
    | mem y hy =>
      obtain ⟨⟨b,i⟩,rfl⟩ := hy
      rcases h with rfl|rfl
      · cases b
        · exact (base i.val).2
        change u*(u*z^i.val) ∈ S
        rw [← mul_assoc, ← sq, ha,sub_mul,mul_assoc]
        exact S.sub_mem (by simpa [Algebra.smul_def] using S.smul_mem (P:ℚ) (base i.val).2)
          (by simpa [Algebra.smul_def] using S.smul_mem (Q:ℚ) (base i.val).1)
      · cases b
        · change u*u^i.val ∈ S
          rw [← pow_succ']
          exact (base _).1
        change u*(a*u^i.val) ∈ S
        rw [mul_left_comm,← pow_succ']
        exact (base _).2
  have aux (x : F) (h : x ∈ Algebra.adjoin ℚ ({a,z} : Set F)) :
      ∀ y ∈ S, x*y ∈ S := by
    induction h using Algebra.adjoin_induction with
    | mem u hu => exact stable u hu
    | algebraMap r => intro y hy; rw [← Algebra.smul_def]; exact S.smul_mem _ hy
    | add x y _ _ ix iy => intro b hb; rw [add_mul]; exact S.add_mem (ix b hb) (iy b hb)
    | mul x y _ _ ix iy => intro b hb; rw [mul_assoc]; exact ix _ (iy _ hb)
  simpa using aux x hx 1 (by simpa using (base 0).1)


open Polynomial in
lemma int_root {P Q : ℤ} {a : F} (ha : a^2 = P*a-Q) : IsIntegral ℤ a := by
  refine ⟨X^2-(C P*X-C Q),monic_X_pow_sub ?_,?_⟩
  · compute_degree!
  simp only [eval₂_sub,eval₂_pow,eval₂_C,eval₂_mul,eval₂_X]
  simp [ha]

open Polynomial in
lemma int_unity {m : ℕ} {z : F} (hm : 0 < m) (hz : z^m = 1) : IsIntegral ℤ z := by
  refine ⟨X^m-C 1,monic_X_pow_sub_C _ hm.ne',?_⟩
  simp [hz]

open Polynomial in
lemma complex_root (P Q : ℤ) : ∃ a : ℂ, a^2 = P*a-Q := by
  let f : ℂ[X] := X^2 - (C (P:ℂ)*X-C (Q:ℂ))
  have hd : f.degree = 2 := by unfold f; compute_degree!
  obtain ⟨a,h⟩ := IsAlgClosed.exists_root f (by rw [hd]; norm_num)
  exact ⟨a,by simpa [Polynomial.IsRoot,f,sub_eq_zero] using h⟩

structure Small (P Q : ℤ) (m : ℕ) (K : Type) [Field K] [NumberField K] where
  a : K
  z : K
  ha : a^2 = P*a-Q
  prim : ∀ i : ℕ, z^i = 1 ↔ m ∣ i
  full : ⊤ ≤ Submodule.span ℚ (Set.range (products a z m))

theorem build_small (P Q : ℤ) {m : ℕ} (hm : 0 < m) :
    ∃ (K : Type) (_i : Field K) (_n : NumberField K), Nonempty (Small P Q m K) := by
  obtain ⟨a,ha⟩ := complex_root P Q
  let z := Complex.exp (2 * Real.pi * Complex.I / (m:ℂ))
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm.ne'
  let K := IntermediateField.adjoin ℚ ({a,z} : Set ℂ)
  have ia : IsIntegral ℚ a := (int_root ha).tower_top
  have iz : IsIntegral ℚ z := (int_unity hm hz.pow_eq_one).tower_top
  letI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin_pair ia iz
  letI : NumberField K := {}
  let u : K := ⟨a, IntermediateField.mem_adjoin_pair_left _ _ _⟩
  let w : K := ⟨z, IntermediateField.mem_adjoin_pair_right _ _ _⟩
  refine ⟨K,inferInstance,inferInstance,⟨⟨u,w,?_,?_,?_⟩⟩⟩
  · apply Subtype.ext
    simpa [u] using ha
  · intro i
    rw [← hz.pow_eq_one_iff_dvd i]
    exact Subtype.ext_iff
  intro x _
  have hx : (x : ℂ) ∈ Algebra.adjoin ℚ ({a,z} : Set ℂ) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic]
    · exact x.property
    intro y hy
    rcases (show y=a ∨ y=z from hy) with rfl|rfl
    · exact ia.isAlgebraic
    · exact iz.isAlgebraic
  let f := K.val.toLinearMap
  have eq : f '' Set.range (products u w m) = Set.range (products a z m) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    obtain ⟨b,j⟩ := i
    cases b <;> simp [products,Function.comp,f,u,w]
  have h := span_pair hm hz.pow_eq_one ha hx
  rw [← eq,← Submodule.map_span] at h
  obtain ⟨y,hy,he⟩ := h
  exact (show y = x from Subtype.ext he) ▸ hy

#print axioms build_small
end Granville

