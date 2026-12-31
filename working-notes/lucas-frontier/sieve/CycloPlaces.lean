import CycloFixed
import LatticeReal

/-! All the real embeddings of ℤ[z+z⁻¹] and chosen complex extensions
to ℤ[z]. The count works for both even and odd conductors greater than 3.
The counting argument adapts FirstPrimes.TracePlaces.card. At even
conductor the midpoint is excluded by coprimality.
Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace FirstPrimes.CycloFixed
open FirstPrimes.TracePlaces FirstPrimes.LatticeBridge Finset Polynomial
open scoped ComplexConjugate

variable {m j : ℕ}

theorem upper_reverse (hm : 3 < m) (hj : j ∈ high m) : m-j ∈ places m := by
  obtain ⟨a,b⟩ := mem_filter.mp hj
  obtain ⟨_,_,c⟩ := info hm a
  have ne : 2*j ≠ m := by
    intro e
    have d := c.dvd_of_dvd_mul_right (show m ∣ 2*j by rw [e])
    exact (show 2 < m by omega).not_ge (Nat.le_of_dvd (by decide) d)
  rw [← TracePlaces.split]
  exact mem_filter.mpr ⟨reverse hm a,by omega⟩

theorem totient_card (hm : 3 < m) : m.totient = 2*(places m).card := by
  have e : (places m).card = (high m).card := by
    apply card_bij (fun j _ => m-j) (fun _ h => rev_low hm h)
    · intro a ha b hb f
      have := (mem_filter.mp ha).2.2
      have := (mem_filter.mp hb).2.2
      omega
    · intro a ha
      have := (info hm (mem_filter.mp ha).1).2.1
      exact ⟨_,upper_reverse hm ha,by omega⟩
  have f := filter_card_add_filter_neg_card_eq_card (s := low m) (fun j => 2*j<m)
  rw [TracePlaces.split] at f
  change (places m).card + (high m).card = m.totient at f
  omega

theorem po_dim (hm : 3 < m) : (po hm).dim = m.totient := by
  rw [← (po hm).natDegree_minpoly,po_min,natDegree_cyclotomic]

theorem trace_eval (hm : 3 < m) (hj : j ∈ places m) :
    aeval (TracePlaces.trace m j) (minpoly ℤ (pf hm).gen) = 0 := by
  have p := (prim hm).pow_of_coprime _ (mem_filter.mp hj).2.1.symm
  rw [pf_min]
  have t := TraceDegree.transport (by omega) (prim hm) p (minpoly.aeval ℤ _)
  rw [← (pair m j).2] at t
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero,← t]
  exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) _ _).symm

theorem trace_inj (hm : 3 < m) : Set.InjOn (TracePlaces.trace m) ↑(places m) := by
  intro a ha b hb e
  rcases lt_trichotomy a b with l|l|l
  · exact ((TracePlaces.mono hm ha hb l).ne e.symm).elim
  · exact l
  · exact ((TracePlaces.mono hm hb ha l).ne e).elim

/-- The upper bound on the real trace degree is attained, because
all lower-half reduced residues give different roots of the polynomial. -/
theorem pf_card (hm : 3 < m) : (places m).card = (pf hm).dim := by
  classical
  have upper := TraceDegree.bound (by omega) (prim hm) (conj_root m)
    (TracePlaces.trace m 1) (by simpa only [pow_one] using (pair m 1).2)
  rw [totient_card hm,← pf_min hm,(pf hm).natDegree_minpoly] at upper
  refine le_antisymm ?_ (by omega)
  let f := minpoly ℤ (pf hm).gen
  have mon : f.Monic := by
    unfold f
    rw [pf_min]
    exact minpoly.monic (int_theta hm)
  have mem : Set.MapsTo (TracePlaces.trace m) ↑(places m) ↑(f.aroots ℝ).toFinset := by
    intro j hj
    exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨mon.ne_zero,trace_eval hm hj⟩)
  apply (card_le_card_of_injOn _ mem (trace_inj hm)).trans
  apply (Multiset.toFinset_card_le _).trans
  apply (card_roots' (f.map (algebraMap ℤ ℝ))).trans
  rw [mon.natDegree_map]
  exact (pf hm).natDegree_minpoly.le

theorem degree_ratio (hm : 3 < m) : (po hm).dim = 2*(pf hm).dim := by
  rw [po_dim,totient_card hm,pf_card hm]

def idx (hm : 3 < m) : Fin (pf hm).dim ≃ ↥(places m) :=
  (equivFinOfCardEq (pf_card hm)).symm

def sigma (hm : 3 < m) (k : Fin (pf hm).dim) : F m →+* ℝ :=
  ((pf hm).lift _ (trace_eval hm (idx hm k).property)).toRingHom

theorem sigma_gen (hm : 3 < m) (k : Fin (pf hm).dim) :
    sigma hm k (pf hm).gen = TracePlaces.trace m (idx hm k).val :=
  (pf hm).lift_gen _ (trace_eval hm (idx hm k).property)

def real (hm : 3 < m) : LatticeReal.Places (pf hm) where
  σ := sigma hm
  inj := by
    intro k l e
    change sigma hm k (pf hm).gen = sigma hm l (pf hm).gen at e
    rw [sigma_gen,sigma_gen] at e
    exact (idx hm).injective (Subtype.ext
      (trace_inj hm (idx hm k).property (idx hm l).property e))

theorem full_eval (hm : 3 < m) (hj : j ∈ places m) :
    aeval (root m ^ j) (minpoly ℤ (po hm).gen) = 0 := by
  have p := (prim hm).pow_of_coprime _ (mem_filter.mp hj).2.1.symm
  rw [po_min,cyclotomic_eq_minpoly p (by omega),minpoly.aeval]

def full (hm : 3 < m) (k : Fin (pf hm).dim) : O m →+* ℂ :=
  ((po hm).lift _ (full_eval hm (idx hm k).property)).toRingHom

theorem full_z (hm : 3 < m) (k : Fin (pf hm).dim) :
    full hm k (z m) = root m ^ (idx hm k).val := by
  rw [← po_gen hm]
  exact (po hm).lift_gen _ (full_eval hm (idx hm k).property)

theorem full_prim (hm : 3 < m) (k : Fin (pf hm).dim) :
    IsPrimitiveRoot (full hm k (z m)) m := by
  rw [full_z]
  exact (prim hm).pow_of_coprime _ (mem_filter.mp (idx hm k).property).2.1.symm

private theorem agree {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (p : _root_.PowerBasis ℤ A) (f : B →+* ℂ) (g : A →+* B) (h : D →+* ℂ) (k : A →+* D)
    (e : f (g p.gen) = h (k p.gen)) (a : A) : f (g a) = h (k a) := by
  let l := (f.comp g).toIntAlgHom
  let r := (h.comp k).toIntAlgHom
  have q : l p.gen = r p.gen := e
  exact DFunLike.congr_fun (p.algHom_ext q) a

theorem real_gen (hm : 3 < m) (k : Fin (pf hm).dim) :
    (real hm).σ k (pf hm).gen = TracePlaces.trace m (idx hm k).val := sigma_gen hm k

theorem extend (hm : 3 < m) (k : Fin (pf hm).dim) (a : F m) :
    full hm k (i hm a) = ((real hm).σ k a : ℂ) := by
  rw [← Complex.ofRealHom_eq_coe]
  refine agree (pf hm) (full hm k) (i hm) Complex.ofRealHom ((real hm).σ k) ?_ a
  rw [Complex.ofRealHom_eq_coe,real_gen,pf_gen,theta_image,map_add,map_pow,
    TraceDegree.inv (by omega) (full_prim hm k),full_z,(pair m _).2]

theorem full_bar (hm : 3 < m) (k : Fin (pf hm).dim) (x : O m) :
    full hm k (bar hm x) = conj (full hm k x) := by
  refine agree (po hm) (full hm k) (bar hm) (starRingEnd ℂ) (full hm k) ?_ x
  rw [po_gen,bar_z,map_pow,TraceDegree.inv (by omega) (full_prim hm k),full_z,(pair m _).1]

#print axioms degree_ratio
#print axioms extend
#print axioms full_bar
end FirstPrimes.CycloFixed
