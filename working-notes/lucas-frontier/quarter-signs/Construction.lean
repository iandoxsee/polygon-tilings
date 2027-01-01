
import PlaceContact

open NumberField Real LucasContact IndexSplit
noncomputable section
namespace Granville
variable {F : Type} [Field F] [NumberField F]
variable {P Q : ℤ} {m n k : ℕ} {L : List ℕ}

open Classical in
def part (x : F) (w : FinitePlace F) : ℝ :=
  if w x = 1 ∧ w (1-x) = 1 then 0 else W w.maximalIdeal

lemma rad_sum (x : F) : ∃ T : Finset (FinitePlace F), rad x = ∑ w ∈ T, part x w := by
  classical
  have eq : rad x = ∑ᶠ w : FinitePlace F, part x w := by
    unfold rad
    rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F))]
    apply finsum_congr
    intro w
    have a (y : F) : w y = 1 ↔ q w.maximalIdeal y = 1 := by
      simpa [av] using av_one w.maximalIdeal y
    unfold part
    simp only [a]
    rfl
  rw [eq]
  by_cases hf : Function.HasFiniteSupport (part x)
  · exact ⟨_,finsum_eq_sum _ hf⟩
  exact ⟨∅, by rw [finsum_of_not_hasFiniteSupport hf, Finset.sum_empty]⟩

open Classical in
lemma bad_bound (x : F) (B : ℤ) (nz : (B:F) ≠ 0) (w : FinitePlace F)
    (hx : w x ≠ 1 → w (B:F) < 1) (hy : w x = 1 → w (1-x) ≤ 1) :
    part x w ≤ (if w (B:F) = 1 ∧ w (1-x) < 1 then W w.maximalIdeal else 0)
       + localMass (B:F) w := by
  have m : 0 ≤ localMass (B:F) w := div_nonneg posLog_nonneg (by positivity)
  unfold part
  split
  · exact add_nonneg (by split; exact W_nonneg _; exact le_rfl) m
  · rename_i bad
    by_cases hb : w (B:F) = 1
    · have h0 : w x = 1 := Classical.byContradiction fun ne => (hx ne).ne hb
      have h1 := lt_of_le_of_ne (hy h0) (fun e => bad ⟨h0,e⟩)
      rw [if_pos ⟨hb,h1⟩]
      exact le_add_of_nonneg_right m
    · rw [if_neg (fun h => hb h.1),zero_add]
      have a : av w.maximalIdeal (B:F) < 1 := by
        exact lt_of_le_of_ne (av_int _ _) (by simpa [av] using hb)
      simpa [av] using one_unit w.maximalIdeal nz a

lemma exclusions (s : Split n 2 m k L) (v : SpecF F)
    (h : av v (badNumber P Q n : F) = 1) :
    ¬ell v ∣ m ∧ ¬(ell v:ℤ) ∣ Q ∧ ¬(ell v:ℤ) ∣ P^2-4*Q := by
  have f : ¬ (ell v:ℤ) ∣ badNumber P Q n := fun d => ((contract v _).mpr d).ne h
  unfold badNumber at f
  refine ⟨fun d => f ?_,fun d => f (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _),
    fun d => f (dvd_mul_of_dvd_right d _)⟩
  have t : (ell v:ℤ) ∣ (n:ℤ) := by exact_mod_cast (s.eq.symm ▸ dvd_mul_of_dvd_left d k : ell v ∣ n)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right t _) _) _

namespace FieldData
variable (a : FieldData P Q m F)

lemma unit_x (s : Split n 2 m k L) (w : FinitePlace F)
    (h : w (badNumber P Q n : F) = 1) :
    w (a.g^k/a.z) = 1 := by
  have b := exclusions (P := P) (Q := Q) s w.maximalIdeal (by simpa [av] using h)
  have e := a.unit_g w.maximalIdeal b.2.1
  have z := a.unit_z w.maximalIdeal s.posM
  simp only [av, FinitePlace.mk_maximalIdeal] at e z
  rw [map_div₀, map_pow, e, z, one_pow, div_one]

lemma support (s : Split n 2 m k L) (nz : (badNumber P Q n : F) ≠ 0) :
    ∃ S : Finset (FinitePlace F),
      (∀ w ∈ S, w (badNumber P Q n : F) = 1 ∧ w (1-a.g^k/a.z) < 1) ∧
      rad (a.g^k/a.z) ≤ (∑ w ∈ S, W w.maximalIdeal) + ht (badNumber P Q n : F) := by
  classical
  obtain ⟨T,ht⟩ := rad_sum (a.g^k/a.z)
  let good (w : FinitePlace F) := w (badNumber P Q n : F) = 1 ∧ w (1-a.g^k/a.z) < 1
  refine ⟨T.filter good,fun w hw => (Finset.mem_filter.mp hw).2,?_⟩
  rw [ht, Finset.sum_filter]
  have b (w : FinitePlace F) := bad_bound (a.g^k/a.z) _ nz w (fun ne => by
    have f : w (badNumber P Q n : F) ≤ 1 := by
      simpa [av] using av_int w.maximalIdeal (badNumber P Q n)
    exact lt_of_le_of_ne f (mt (a.unit_x s w) ne)) (fun hw => by
      rw [sub_eq_add_neg]
      exact le_trans (FinitePlace.add_le w _ _) (by rw [map_one, map_neg_eq_map, hw, max_self]))
  have h := Finset.sum_le_sum (s := T) (fun w _ => b w)
  rw [Finset.sum_add_distrib] at h
  exact h.trans (add_le_add_right (selected _ T) _)

include a in
theorem model (s : Split n 2 m k L) (hp : Admissible P Q) :
    Nonempty (Model P Q n m k L F) := by
  classical
  have hn : 0 < n := s.eq.symm ▸ Nat.mul_pos s.posM s.posK
  have nb : badNumber P Q n ≠ 0 := by
    unfold badNumber
    exact mul_ne_zero (mul_ne_zero (by positivity) hp.2.1) hp.2.2.2.1
  obtain ⟨S,hS,hb⟩ := a.support s (by exact_mod_cast nb)
  have validRows (w : FinitePlace F) : ∃ r : Row P Q k m, w ∈ S → a.ValidRow w.maximalIdeal k r := by
    by_cases hw : w ∈ S
    · obtain ⟨unit,hit⟩ := hS w hw
      obtain ⟨free,hq,hd⟩ := exclusions (P := P) (Q := Q) s w.maximalIdeal (by simpa [av] using unit)
      obtain ⟨r,hr⟩ := a.valid w.maximalIdeal s.posM s.posK free hq hd (by simpa [av] using hit)
      exact ⟨r,fun _ => hr⟩
    exact ⟨⟨1,2,by decide,0,0,A w.maximalIdeal,inferInstance,fun hh => by contradiction⟩,
      fun h => (hw h).elim⟩
  choose r hr using validRows
  refine ⟨⟨a.g,a.z,a.zpow,div_ne_zero (pow_ne_zero k a.gne) (a.znz s.posM),a.nz s.posM s.posK,
    a.hsmall,a.htwo,a.degree,a.disc,S,r,fun w => W w.maximalIdeal,fun w _ => W_nonneg _,
    fun w hw => (hr w hw).1,hb.trans (add_le_add_right (a.badHt n hn) _),?_,?_⟩⟩
  · intro w hw
    simpa only [av,FinitePlace.mk_maximalIdeal] using (hr w hw).2.1
  intro p pL i j eq sm w hw
  simpa only [av,FinitePlace.mk_maximalIdeal] using
    (hr w hw).2.2 p i ((s.mem p).mp pL).2.1
end FieldData

def Fields : Prop :=
  ∀ P Q, Admissible P Q → ∀ m : ℕ, 0 < m →
    ∃ (F : Type) (_inst : Field F) (_nf : NumberField F), Nonempty (FieldData P Q m F)

theorem from_fields (fields : Fields) : Construction := by
  intro P Q hp n m k L s
  obtain ⟨F,i,nf,⟨a⟩⟩ := fields P Q hp m s.posM
  exact ⟨F,i,nf,a.model s hp⟩

#print axioms from_fields
end Granville

