import FirstPrimes.TraceDegree
import FirstPrimes.LatticeBridge
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace FirstPrimes.TracePlaces
open FirstPrimes.LatticeBridge FirstPrimes.PowerBasis FirstPrimes.LucasTarget
open FirstPrimes.RankFactors FirstPrimes.ExplicitComparison Finset
open scoped ComplexConjugate Real
variable {m j : ℕ}

def low (m : ℕ) := (range m).filter (fun j => m.Coprime j)
def high (m : ℕ) := (low m).filter (fun j => ¬2*j<m)

theorem split (m : ℕ) : (low m).filter (fun j => 2*j<m) = places m := by
  simp [low,places,filter_filter]

theorem info (hm : 3<m) (hj : j ∈ low m) : 0<j ∧ j<m ∧ m.Coprime j := by
  obtain ⟨h,c⟩ := mem_filter.mp hj
  refine ⟨?_,mem_range.mp h,c⟩
  by_contra! l
  rw [show j=0 by omega,Nat.coprime_zero_right] at c;omega

theorem reverse (hm : 3<m) (hj : j ∈ low m) : m-j ∈ low m := by
  obtain ⟨a,b,c⟩ := info hm hj
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),(Nat.coprime_self_sub_right b.le).mpr c⟩

theorem rev_low (hm : 3<m) (hj : j ∈ places m) : m-j ∈ high m := by
  rw [← split] at hj
  obtain ⟨a,b⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨reverse hm a,by omega⟩

theorem rev_high (hm : 3<m) (o : Odd m) (hj : j ∈ high m) : m-j ∈ places m := by
  obtain ⟨a,b⟩ := mem_filter.mp hj
  rw [← split]
  rw [Nat.odd_iff] at o
  exact mem_filter.mpr ⟨reverse hm a,by omega⟩

theorem card (hm : 3<m) (o : Odd m) : m.totient = 2*(places m).card := by
  have e : (places m).card = (high m).card := by
    apply card_bij (fun j _ => m-j) (fun _ h => rev_low hm h)
    · intro i hi j hj f
      have := (mem_filter.mp hi).2.2
      have := (mem_filter.mp hj).2.2
      omega
    · intro j hj
      have := (info hm (mem_filter.mp hj).1).2.1
      exact ⟨_,rev_high hm o hj,by omega⟩
  have f := filter_card_add_filter_neg_card_eq_card (s := low m) (fun j => 2*j<m)
  rw [split] at f
  change (places m).card + (high m).card = m.totient at f
  omega

def ang (m j : ℕ) : ℝ := j*π/m
def trace (m j : ℕ) : ℝ := 2 * Real.cos (2*ang m j)
def root (m : ℕ) : ℂ := Complex.exp (2 * ↑π * Complex.I / ↑m)

theorem prim (hm : 3<m) : IsPrimitiveRoot (root m) m :=
  Complex.isPrimitiveRoot_exp _ (by omega)

theorem spell (m j : ℕ) :
    root m ^ j = Complex.exp (↑(2*ang m j) * Complex.I) := by
  rw [root,← Complex.exp_nat_mul,ang]
  push_cast
  congr 1;ring

theorem pair (m j : ℕ) : conj (root m ^ j) = (root m ^ j)⁻¹ ∧
    (trace m j : ℂ) = root m ^ j + (root m ^ j)⁻¹ := by
  rw [spell]
  have g (x : ℝ) : conj (Complex.exp (↑x*Complex.I)) = (Complex.exp (↑x*Complex.I))⁻¹ := by
    rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.exp_neg]
  exact ⟨g _,by rw [← g,Complex.add_conj,Complex.exp_ofReal_mul_I_re];rfl⟩

theorem fold (hm : 3<m) (o : Odd m) (g : ℂ → ℂ) :
    ∏ z ∈ primitiveRoots m ℂ, g (z+z⁻¹) = (∏ j ∈ places m, g (trace m j))^2 := by
  let f := fun j : ℕ => root m ^ j
  have p := prim hm
  have inj : Set.InjOn f ↑(low m) :=
    fun _ hi _ hj e => p.pow_inj (info hm hi).2.1 (info hm hj).2.1 e
  have im : (low m).image f = primitiveRoots m ℂ := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact (mem_primitiveRoots (by omega : 0<m)).mpr
        (p.pow_of_coprime _ (info hm hj).2.2.symm)
    · rw [card_image_iff.mpr inj,p.card_primitiveRoots,Nat.totient_eq_card_coprime]
      exact le_rfl
  have sym : ∏ j ∈ places m, g (trace m j) = ∏ j ∈ high m, g (trace m j) := by
    apply prod_bij (fun j _ => m-j) (fun _ h => rev_low hm h)
    · intro i hi j hj e
      have := (mem_filter.mp hi).2.2
      have := (mem_filter.mp hj).2.2
      omega
    · intro j hj
      have := (info hm (mem_filter.mp hj).1).2.1
      exact ⟨_,rev_high hm o hj,by omega⟩
    · intro i hi
      have le := (mem_filter.mp hi).2.2
      have nn := p.ne_zero (by omega)
      rw [(pair m i).2,(pair m (m-i)).2,pow_sub₀ _ nn (by omega),p.pow_eq_one,
        one_mul,inv_inv,add_comm]
  rw [← im,prod_image inj]
  have e : ∏ j ∈ low m, g (f j + (f j)⁻¹) = ∏ j ∈ low m, g (trace m j) :=
    prod_congr rfl (fun j _ => congrArg g (pair m j).2.symm)
  rw [e,← prod_filter_mul_prod_filter_not _ (fun j => 2*j<m),split,sq]
  exact congrArg (fun z => (∏ j ∈ places m, g (trace m j))*z) sym.symm

theorem ang_lt (hm : 3<m) (hj : j ∈ places m) : 0 ≤ 2*ang m j ∧ 2*ang m j < π := by
  have a := (mem_filter.mp hj).2.2
  have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0<m)
  unfold ang
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ mp,← mul_assoc,mul_comm π]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast a) Real.pi_pos

theorem mono (hm : 3<m) {i : ℕ} (hi : i ∈ places m) (hj : j ∈ places m) (l : i<j) :
    trace m j < trace m i := by
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0:ℝ)<2)
  apply Real.cos_lt_cos_of_nonneg_of_le_pi (ang_lt hm hi).1 (ang_lt hm hj).2.le
  unfold ang
  gcongr

theorem model (hm : 3<m) (o : Odd m) {k : ℕ} (s : Idx k ≃ ↥(places m)) :
    ∃ T, Model (fun i => trace m (s i)) T := by
  apply TraceDegree.model (m:=m) (by omega)
  · intro i j e
    rcases lt_trichotomy (s i).val (s j).val with g|g|g
    · exact ((mono hm (s i).property (s j).property g).ne e.symm).elim
    · exact s.injective (Subtype.ext g)
    · exact ((mono hm (s j).property (s i).property g).ne e).elim
  · rw [card hm o,← Fintype.card_coe,← Fintype.card_congr s,Fintype.card_fin]
  · intro i
    exact ⟨_,(prim hm).pow_of_coprime _ (mem_filter.mp (s i).property).2.1.symm,pair m _⟩

theorem sides (hm : 3<m) (o : Odd m) (hj : j ∈ places m) :
    ((trace m j < 1 ∧ m<6*j) ∨ (1<trace m j ∧ 6*j<m)) ∧
    ((-1<trace m j ∧ 3*j<m) ∨ (trace m j< -1 ∧ m<3*j)) := by
  have c := (mem_filter.mp hj).2.1
  have ne : 3*j ≠ m := by
    intro e
    have d := c.dvd_of_dvd_mul_right (show m ∣ 3*j by rw [e])
    exact hm.not_ge (Nat.le_of_dvd (by decide : 0<3) d)
  have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0<m)
  obtain ⟨a,b⟩ := ang_lt hm hj
  have p := Real.pi_pos
  have x : (0:ℝ) < π/3 := by positivity
  have y : π/3 < π := by linarith
  have u : 2*ang m j < π/3 ↔ 6*j<m := by
    rw [ang,← mul_div_assoc,div_lt_div_iff₀ mp (by norm_num)]
    rw [show (2*((j:ℝ)*π))*3 = π*(6*j) by ring,mul_lt_mul_iff_right₀ p]
    norm_cast
  have v : 2*ang m j < π-π/3 ↔ 3*j<m := by
    rw [ang,← mul_div_assoc,div_lt_iff₀ mp]
    rw [show 2*((j:ℝ)*π)=(π-π/3)*(3*j) by ring,mul_lt_mul_iff_right₀ (by linarith : 0<π-π/3)]
    norm_cast
  have t := Real.cos_pi_div_three
  have t' := Real.cos_pi_sub (π/3)
  unfold trace
  constructor
  · by_cases h : 6*j<m
    · exact Or.inr ⟨by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi a y.le (u.mpr h)],h⟩
    have no : 6*j ≠ m := by rw [Nat.odd_iff] at o;omega
    have g : π/3 < 2*ang m j := by
      rw [ang,← mul_div_assoc,lt_div_iff₀ mp]
      rw [show 2*((j:ℝ)*π)=π/3*(6*j) by ring,mul_lt_mul_iff_right₀ x]
      exact_mod_cast (by omega : m<6*j)
    exact Or.inl ⟨by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi x.le b.le g],by omega⟩
  · by_cases h : 3*j<m
    · exact Or.inl ⟨by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi a (by linarith : π-π/3 ≤ π) (v.mpr h)],h⟩
    have g : π-π/3 < 2*ang m j := by
      rw [ang,← mul_div_assoc,lt_div_iff₀ mp]
      rw [show 2*((j:ℝ)*π)=(π-π/3)*(3*j) by ring,mul_lt_mul_iff_right₀ (by linarith : 0<π-π/3)]
      exact_mod_cast (by omega : m<3*j)
    exact Or.inr ⟨by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) b.le g],by omega⟩

end FirstPrimes.TracePlaces
