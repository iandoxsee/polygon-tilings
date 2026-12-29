import PairGlue

/-! Odd averages preserve the one-bit compatibility test. -/
namespace FirstPrimes.PairGlue
open LinearMap
variable {G H L B : Type} [CommGroup G] [CommGroup H] [CommGroup L]
  [Fintype G] [Fintype B]

theorem average_alone (p : G →* H) (s : G →* L)
    (crt : ∀ z : H, ∃ g, p g=z ∧ s g=1) (a : G → F) (b : H → F) (c : L → F)
    (odd : Odd (Fintype.card B)) (r : B → H) (x : H → F) :
    let K := ker (op (MonoidHom.id G) a)
    let P := op p b
    let S := op s c
    x ∈ available K P →
     (x ∈ alone K P S ↔ (∑ i, (fun v => x (v * r i))) ∈ alone K P S) := by
  intro K P S hx
  obtain ⟨w,hw,rfl⟩ := hx
  have step (i : B) :
      (fun v => P w (v * r i)) - P w ∈ alone K P S := by
    obtain ⟨g,e,f⟩ := crt (r i)
    let z := fun j => w (g⁻¹*j)
    have hz : z ∈ K := by
      change op (MonoidHom.id G) a z = 0
      unfold z
      rw [translate,mem_ker.mp hw]
      rfl
    have hp : P z = (fun v => P w (v * r i)) := by
      unfold P z
      rw [translate,e]
      rfl
    have hs : S z = S w := by
      unfold S z
      rw [translate,f]
      ext; simp
    exact ⟨z-w,⟨K.sub_mem hz hw,mem_ker.mpr (by rw [map_sub,hs,sub_self])⟩,
      by rw [map_sub,hp]⟩
  have sub := (alone K P S).sum_mem (t:=Finset.univ) (fun i _ => step i)
  have oddF : (↑(Fintype.card B) : F) = 1 := by
    rw [← ZMod.natCast_mod _ 2,Nat.odd_iff.mp odd,Nat.cast_one]
  have same : (Fintype.card B) • P w = P w := by
    ext v
    rw [Pi.smul_apply,nsmul_eq_mul,oddF,one_mul]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,same] at sub
  constructor
  · intro h
    simpa only [sub_add_cancel] using (alone K P S).add_mem sub h
  · intro h
    simpa only [sub_sub_cancel] using (alone K P S).sub_mem h sub

#print axioms average_alone

section Shared
open Module
variable {W I D : Type} [AddCommGroup W] [Module F W] [Fintype I]
  [AddCommGroup D] [Module F D]

/-- When the two functionals agree on every change preserving the top and
are nonzero there, their equality is the complete remaining condition. -/
theorem shared_bit (K : Submodule F W) (P : W →ₗ[F] (I → F)) (S : W →ₗ[F] D)
    (bound : finrank F (available K P) ≤ finrank F (alone K P S)+1)
    (f : (I → F) →ₗ[F] F) (g : D →ₗ[F] F)
    (tie : ∀ w ∈ K, f (P w)=g (S w)) (nz : ∃ w ∈ K, f (P w)≠0)
    {x : I → F} {y : D} (hx : x ∈ available K P) (hy : y ∈ available K S) :
    (∃ w ∈ K, P w=x ∧ S w=y) ↔ f x=g y := by
  constructor
  · rintro ⟨w,hw,rfl,rfl⟩
    exact tie w hw
  · intro e
    obtain ⟨v,hv,rfl⟩ := hy
    obtain ⟨z,hz,hn⟩ := nz
    have zero {u} (hu : u ∈ alone K P S) : f u=0 := by
      obtain ⟨w,⟨hw,hs⟩,rfl⟩ := hu
      rw [tie w hw,mem_ker.mp hs,map_zero]
    have le : alone K P S ≤ available K P := Submodule.map_mono inf_le_left
    have h : x-P v ∈ alone K P S := by
      by_contra hno
      have hd := same_coset le bound ((available K P).sub_mem hx ⟨v,hv,rfl⟩)
        ⟨z,hz,rfl⟩ hno (fun hh => hn (zero hh))
      have bad := zero hd
      rw [map_sub,map_sub,e,← tie v hv,sub_self,zero_sub,neg_eq_zero] at bad
      exact hn bad
    obtain ⟨u,⟨hu,hs⟩,hp⟩ := h
    exact ⟨u+v,K.add_mem hu hv,by rw [map_add,hp,sub_add_cancel],
      by rw [map_add,mem_ker.mp hs,zero_add]⟩

#print axioms shared_bit
end Shared
end FirstPrimes.PairGlue
