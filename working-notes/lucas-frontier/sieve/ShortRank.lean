import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log

/-! From short binary relations to rank.

A collision of two subset sums yields a zero sum on their symmetric
difference. On a fixed layer this difference also has even size. When
all short relations are excluded, counting every layer through t gives
the binary Hamming bound, including for vectors in a linear map's range.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.ShortRank
open Finset

variable {ι V : Type*} [AddCommGroup V] {S A B : Finset ι} {t : ℕ} {v : ι → V}

/-- The labels can form any finite subset of a larger type. -/
def NoShort (S : Finset ι) (v : ι → V) (t : ℕ) : Prop :=
  ∀ D : Finset ι, D ⊆ S → D.Nonempty → D.card ≤ 2*t → ∑ i ∈ D, v i ≠ 0

def NoShortEven (S : Finset ι) (v : ι → V) (t : ℕ) : Prop :=
  ∀ D : Finset ι, D ⊆ S → D.Nonempty → D.card ≤ 2*t → Even D.card → ∑ i ∈ D, v i ≠ 0

theorem NoShort.even (h : NoShort S v t) : NoShortEven S v t :=
  fun D sub non le _ => h D sub non le

/-- Different subset sizes are allowed. -/
theorem collision (two : ∀ x : V, x+x = 0) (ha : A ⊆ S) (hb : B ⊆ S) (ne : A ≠ B)
    (same : ∑ i ∈ A, v i = ∑ i ∈ B, v i) :
    ∃ D : Finset ι, D ⊆ S ∧ D.Nonempty ∧ D.card ≤ A.card+B.card ∧
      (A.card = B.card → Even D.card) ∧ ∑ i ∈ D, v i = 0 := by
  classical
  let D := (A \ B) ∪ (B \ A)
  have disj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have sub : D ⊆ S :=
    union_subset (sdiff_subset.trans ha) (sdiff_subset.trans hb)
  refine ⟨D,sub,?_,?_,?_,?_⟩
  · by_contra empty
    rw [not_nonempty_iff_eq_empty] at empty
    have h := union_eq_empty.mp empty
    exact ne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp h.1)
      (sdiff_eq_empty_iff_subset.mp h.2))
  · unfold D
    rw [card_union_of_disjoint disj]
    exact Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset)
  · intro eq
    have l := card_sdiff_of_subset (inter_subset_left : A ∩ B ⊆ A)
    have r := card_sdiff_of_subset (inter_subset_right : A ∩ B ⊆ B)
    rw [sdiff_inter_self_left,eq] at l
    rw [sdiff_inter_self_right] at r
    exact ⟨(B \ A).card,by unfold D; rw [card_union_of_disjoint disj,l,r]⟩
  · have l := sum_sdiff (f:=v) (inter_subset_left : A ∩ B ⊆ A)
    have r := sum_sdiff (f:=v) (inter_subset_right : A ∩ B ⊆ B)
    rw [sdiff_inter_self_left,same] at l
    rw [sdiff_inter_self_right] at r
    unfold D
    rw [sum_union disj,add_right_cancel (l.trans r.symm),two]

theorem layer_injective (two : ∀ x : V, x+x = 0) (short : NoShortEven S v t) :
    Set.InjOn (fun D : Finset ι => ∑ i ∈ D, v i) (S.powersetCard t : Set (Finset ι)) := by
  intro A ha B hb same
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
  by_contra ne
  obtain ⟨D,sub,non,le,ev,zero⟩ := collision (v:=v) two sa sb ne same
  exact short D sub non (by omega) (ev (ca.trans cb.symm)) zero

theorem layer_count (two : ∀ x : V, x+x = 0) (short : NoShortEven S v t)
    [DecidableEq V] :
    ((S.powersetCard t).image (fun D => ∑ i ∈ D, v i)).card = S.card.choose t := by
  rw [card_image_of_injOn (layer_injective two short),card_powersetCard]

theorem choose_le [Fintype V] (two : ∀ x : V, x+x = 0) (short : NoShortEven S v t) :
    S.card.choose t ≤ Fintype.card V := by
  classical
  rw [← layer_count two short]
  exact card_le_univ _

def ball (S : Finset ι) (t : ℕ) := S.powerset.filter (fun D => D.card ≤ t)

theorem ball_card (S : Finset ι) (t : ℕ) :
    (ball S t).card = ∑ j ∈ range (t+1), S.card.choose j := by
  have h := sum_card_fiberwise_eq_card_filter S.powerset (range (t+1)) Finset.card
  simp only [mem_range,Nat.lt_succ_iff] at h
  refine h.symm.trans (sum_congr rfl ?_)
  intro j _
  have eq : S.powerset.filter (fun D => D.card = j) = S.powersetCard j := by
    ext D
    rw [mem_filter,mem_powerset,mem_powersetCard]
  rw [eq,card_powersetCard]

theorem ball_injective (two : ∀ x : V, x+x = 0) (short : NoShort S v t) :
    Set.InjOn (fun D : Finset ι => ∑ i ∈ D, v i) (ball S t : Set (Finset ι)) := by
  intro A ha B hb same
  obtain ⟨sa,ca⟩ := mem_filter.mp ha
  obtain ⟨sb,cb⟩ := mem_filter.mp hb
  by_contra ne
  obtain ⟨D,sub,non,le,_,zero⟩ := collision (v:=v) two (mem_powerset.mp sa)
    (mem_powerset.mp sb) ne same
  exact short D sub non (by omega) zero

theorem hamming [Fintype V] (two : ∀ x : V, x+x = 0) (short : NoShort S v t) :
    (∑ j ∈ range (t+1), S.card.choose j) ≤ Fintype.card V := by
  classical
  rw [← ball_card,← card_image_of_injOn (ball_injective two short)]
  exact card_le_univ _

section Binary

variable [Module (ZMod 2) V]

private theorem binary_two (x : V) : x+x = 0 := by
  rw [← two_smul (ZMod 2),show (2:ZMod 2)=0 by decide,zero_smul]

theorem rank_bound [Module.Finite (ZMod 2) V] (short : NoShort S v t) :
    (∑ j ∈ range (t+1), S.card.choose j) ≤ 2 ^ Module.finrank (ZMod 2) V := by
  letI := Module.finite_of_finite (ZMod 2) (M:=V)
  letI := Fintype.ofFinite V
  have h := hamming binary_two short
  rwa [Module.card_eq_pow_finrank (K:=ZMod 2), ZMod.card] at h

theorem even_rank_bound [Module.Finite (ZMod 2) V] (short : NoShortEven S v t) :
    S.card.choose t ≤ 2 ^ Module.finrank (ZMod 2) V := by
  letI := Module.finite_of_finite (ZMod 2) (M:=V)
  letI := Fintype.ofFinite V
  have h := choose_le binary_two short
  rwa [Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card] at h

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (F : V →ₗ[ZMod 2] W) [Module.Finite (ZMod 2) (LinearMap.range F)]

/-- Only the range needs to be finite-dimensional. No linear
independence of the input vectors is assumed. -/
theorem operator_bound (short : NoShort S (fun i => F (v i)) t) :
    (∑ j ∈ range (t+1), S.card.choose j) ≤
      2 ^ Module.finrank (ZMod 2) (LinearMap.range F) := by
  apply rank_bound (v:=fun i => F.rangeRestrict (v i))
  intro D sub non le eq
  apply short D sub non le
  rw [← map_sum] at eq ⊢
  exact congrArg Subtype.val eq

/-- If only even relations can be ruled out, a single binomial
coefficient still supplies the lower bound. -/
theorem operator_even_bound (short : NoShortEven S (fun i => F (v i)) t) :
    S.card.choose t ≤ 2 ^ Module.finrank (ZMod 2) (LinearMap.range F) := by
  apply even_rank_bound (v:=fun i => F.rangeRestrict (v i))
  intro D sub non le ev eq
  apply short D sub non le ev
  rw [← map_sum] at eq ⊢
  exact congrArg Subtype.val eq

theorem operator_rank (short : NoShort S (fun i => F (v i)) t) :
    Nat.clog 2 (∑ j ∈ range (t+1), S.card.choose j) ≤
      Module.finrank (ZMod 2) (LinearMap.range F) :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (operator_bound F short)

/-- Contrapositive: a small image exhibits a nonempty short sum
of the input vectors lying in the kernel. -/
theorem short_kernel (small : 2 ^ Module.finrank (ZMod 2) (LinearMap.range F) <
    ∑ j ∈ range (t+1), S.card.choose j) (v : ι → V) :
    ∃ D : Finset ι, D ⊆ S ∧ D.Nonempty ∧ D.card ≤ 2*t ∧
      (∑ i ∈ D, v i) ∈ LinearMap.ker F := by
  by_contra! no
  apply small.not_ge
  apply operator_bound F (v:=v)
  intro D sub non le eq
  apply no D sub non le
  rw [LinearMap.mem_ker,map_sum]
  exact eq

end Binary

#print axioms collision
#print axioms layer_injective
#print axioms layer_count
#print axioms choose_le
#print axioms ball_card
#print axioms ball_injective
#print axioms hamming
#print axioms rank_bound
#print axioms even_rank_bound
#print axioms operator_bound
#print axioms operator_even_bound
#print axioms operator_rank
#print axioms short_kernel

end FirstPrimes.ShortRank
