import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Exact compatibility of the two lower images of a singular operator. -/
namespace FirstPrimes.PairGlue
open Module LinearMap
abbrev F := ZMod 2
variable {W V I : Type} [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]
  [Fintype I]

/-- Lower-level changes available while preserving the upper equation. -/
def available (K : Submodule F W) (P : W →ₗ[F] V) := K.map P

/-- Changes that keep the other lower level fixed as well. -/
def alone {D : Type} [AddCommGroup D] [Module F D]
    (K : Submodule F W) (P : W →ₗ[F] V) (S : W →ₗ[F] D) :=
  (K ⊓ ker S).map P

def diff (t : I → I) : (I → F) →ₗ[F] (I → F) where
  toFun f i := f (t i) - f i
  map_add' f g := by ext; simp; abel
  map_smul' c f := by ext; simp [mul_sub]

omit [Fintype I] in
theorem fixed_le_one (t : I → I) (i : I) (orbit : ∀ j, ∃ n : ℕ, t^[n] i = j) :
    finrank F (ker (diff t)) ≤ 1 := by
  let ev : ker (diff t) →ₗ[F] F := (LinearMap.proj i).comp (ker (diff t)).subtype
  have fix (f : ker (diff t)) (j : I) : f.val j = f.val i := by
    obtain ⟨n,rfl⟩ := orbit j
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (sub_eq_zero.mp (congrFun (mem_ker.mp f.property) _)).trans ih
  have inj : Function.Injective ev := by
    intro f g e
    exact Subtype.ext (funext fun j => (fix f j).trans (e.trans (fix g j).symm))
  simpa using LinearMap.finrank_le_finrank_of_injective inj

private theorem rank_drop {D : Type} [AddCommGroup D] [Module F D]
    [FiniteDimensional F D] (J H : Submodule F D) (f : D →ₗ[F] D)
    (small : finrank F (ker f) ≤ 1) (sub : ∀ z ∈ J, f z ∈ H) :
    finrank F J ≤ finrank F H + 1 := by
  have inc : range (f.domRestrict J) ≤ H := by
    rintro _ ⟨x,rfl⟩
    exact sub x x.property
  have ks : (ker (f.domRestrict J)).map J.subtype ≤ ker f := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have ku := (Submodule.finrank_mono ks).trans small
  rw [Submodule.finrank_map_subtype_eq] at ku
  exact (f.domRestrict J).finrank_range_add_finrank_ker.symm.le.trans
    (Nat.add_le_add (Submodule.finrank_mono inc) ku)

theorem one_bit (K : Submodule F W) (P : W →ₗ[F] (I → F)) (S : W →ₗ[F] V)
    (t : I → I) (i : I) (orbit : ∀ j, ∃ n : ℕ, t^[n] i = j)
    (lift : ∀ w ∈ K, ∃ w' ∈ K, P w' = P w ∘ t ∧ S w' = S w) :
    finrank F (available K P) ≤ finrank F (alone K P S) + 1 := by
  apply rank_drop _ _ (diff t) (fixed_le_one t i orbit)
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨w',hw',ep,es⟩ := lift w hw
  refine ⟨w'-w,⟨K.sub_mem hw' hw,mem_ker.mpr ?_⟩,?_⟩
  · rw [map_sub,es,sub_self]
  · rw [map_sub,ep];rfl

#print axioms one_bit

theorem same_coset {D : Type} [AddCommGroup D] [Module F D] [FiniteDimensional F D]
    {H J : Submodule F D} (le : H ≤ J) (bound : finrank F J ≤ finrank F H+1)
    {x y : D} (hx : x ∈ J) (hy : y ∈ J) (nx : x ∉ H) (ny : y ∉ H) : x-y ∈ H := by
  let M := H ⊔ Submodule.span F {y}
  have yy : y ∈ M := (show Submodule.span F {y} ≤ M from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton y))
  have hm : H < M := lt_of_le_not_ge le_sup_left (fun h => ny (h yy))
  have lo := Submodule.finrank_lt_finrank_of_lt hm
  have eq : M = J := Submodule.eq_of_le_of_finrank_le
    (sup_le le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy))) (by omega)
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (show x ∈ M from eq.symm ▸ hx)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rcases (show ∀ c : F, c=0 ∨ c=1 by decide) c with rfl|rfl
  · simp only [zero_smul,add_zero] at he
    exact (nx (he ▸ hu)).elim
  · rw [one_smul] at he
    rw [← he,add_sub_cancel_right]
    exact hu

/-- Given a common upper solution, test the two residuals separately and
compare the two membership bits. This works even for a singular upper map. -/
theorem joint_iff (K : Submodule F W) (P : W →ₗ[F] (I → F)) (S : W →ₗ[F] V)
    (bound : finrank F (available K P) ≤ finrank F (alone K P S)+1)
    (x : I → F) (y : V) :
    (∃ w ∈ K, P w=x ∧ S w=y) ↔
      x ∈ available K P ∧ y ∈ available K S ∧ (x ∈ alone K P S ↔ y ∈ alone K S P) := by
  constructor
  · rintro ⟨w,hw,rfl,rfl⟩
    refine ⟨⟨w,hw,rfl⟩,⟨w,hw,rfl⟩,?_⟩
    constructor
    · rintro ⟨v,⟨hv,h0⟩,e⟩
      exact ⟨w-v,⟨K.sub_mem hw hv,mem_ker.mpr (by rw [map_sub,e,sub_self])⟩,
        by rw [map_sub,mem_ker.mp h0,sub_zero]⟩
    · rintro ⟨v,⟨hv,h0⟩,e⟩
      exact ⟨w-v,⟨K.sub_mem hw hv,mem_ker.mpr (by rw [map_sub,e,sub_self])⟩,
        by rw [map_sub,mem_ker.mp h0,sub_zero]⟩
  · rintro ⟨hx,⟨v,hv,rfl⟩,he⟩
    have le : alone K P S ≤ available K P := Submodule.map_mono inf_le_left
    have e : x-P v ∈ alone K P S := by
      by_cases h : x ∈ alone K P S
      · obtain ⟨z,⟨hz,hp⟩,hs⟩ := he.mp h
        apply (alone K P S).sub_mem h
        exact ⟨v-z,⟨K.sub_mem hv hz,mem_ker.mpr (by rw [map_sub,hs,sub_self])⟩,
          by rw [map_sub,mem_ker.mp hp,sub_zero]⟩
      · apply same_coset le bound hx ⟨v,hv,rfl⟩ h
        rintro ⟨z,⟨hz,hs⟩,hp⟩
        exact h (he.mpr ⟨v-z,⟨K.sub_mem hv hz,mem_ker.mpr (by rw [map_sub,hp,sub_self])⟩,
          by rw [map_sub,mem_ker.mp hs,sub_zero]⟩)
    obtain ⟨z,⟨hz,hs⟩,hp⟩ := e
    exact ⟨z+v,K.add_mem hz hv,by rw [map_add,hp,sub_add_cancel],
      by rw [map_add,mem_ker.mp hs,zero_add]⟩

#print axioms joint_iff

section Convolution
variable {G H L : Type} [CommGroup G] [CommGroup H] [CommGroup L]
  [Fintype G] [Fintype H] [IsCyclic H]

/-- In the application, a is the outside-interval indicator. -/
def op (p : G →* H) (a : H → F) : (G → F) →ₗ[F] (H → F) where
  toFun w v := ∑ j, w j * a (v * p j)
  map_add' w z := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c w := by ext; simp [Finset.mul_sum, mul_assoc]

omit [Fintype H] [IsCyclic H] in
theorem translate (p : G →* H) (a : H → F) (w : G → F) (g : G) :
    op p a (fun j => w (g⁻¹*j)) = op p a w ∘ (fun v => v * p g) := by
  funext v
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro j
  simp [mul_assoc]

/-- No nonsingularity hypothesis. The simultaneous lift of a generator of
one lower group and the identity of the other is supplied by CRT. -/
theorem convolution_bound (p : G →* H) (s : G →* L)
    (crt : ∀ z : H, ∃ g, p g=z ∧ s g=1) (a : G → F) (b : H → F) (c : L → F) :
    finrank F (available (ker (op (MonoidHom.id G) a)) (op p b)) ≤
      finrank F (alone (ker (op (MonoidHom.id G) a)) (op p b) (op s c)) + 1 := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_monoid_generator (α:=H)
  obtain ⟨g,hg,sg⟩ := crt z
  apply one_bit _ _ _ (fun x => x*z) 1
  · intro j
    obtain ⟨n,hn⟩ := hz j
    refine ⟨n,?_⟩
    have e (k : ℕ) : (fun x : H => x*z)^[k] 1 = z^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply',ih,pow_succ]
    exact (e n).trans hn
  · intro w hw
    refine ⟨fun j => w (g⁻¹*j),?_,?_,?_⟩
    · rw [mem_ker,translate,mem_ker.mp hw];rfl
    · rw [translate,hg]
    · rw [translate,sg];ext; simp

theorem convolution_iff (p : G →* H) (s : G →* L)
    (crt : ∀ z : H, ∃ g, p g=z ∧ s g=1) (a : G → F) (b : H → F) (c : L → F)
    (w₀ : G → F) (x : H → F) (y : L → F) :
    let A := op (MonoidHom.id G) a
    let P := op p b
    let S := op s c
    let dx := x - P w₀
    let dy := y - S w₀
    (∃ w, A w=A w₀ ∧ P w=x ∧ S w=y) ↔
      dx ∈ available (ker A) P ∧ dy ∈ available (ker A) S ∧
      (dx ∈ alone (ker A) P S ↔ dy ∈ alone (ker A) S P) := by
  intro A P S dx dy
  rw [← joint_iff _ _ _ (convolution_bound p s crt a b c)]
  constructor
  · rintro ⟨w,e,f,h⟩
    exact ⟨w-w₀,mem_ker.mpr (by rw [map_sub,e,sub_self]),by rw [map_sub,f],
      by rw [map_sub,h]⟩
  · rintro ⟨w,e,f,h⟩
    exact ⟨w+w₀,by rw [map_add,mem_ker.mp e,zero_add],
      by rw [map_add,f]; exact sub_add_cancel _ _,by rw [map_add,h];exact sub_add_cancel _ _⟩

#print axioms convolution_bound
#print axioms convolution_iff
end Convolution
end FirstPrimes.PairGlue
