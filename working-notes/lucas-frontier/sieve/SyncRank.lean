import BinarySync
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Set.Card

namespace FirstPrimes.BinarySync
variable {B W : Type*} [CommRing B] [AddCommGroup W]

/-- The binary choice space F. Its elements are independent bits in the
components of the residue ring. -/
def bits (h₂ : (2:B) = 0) : AddSubgroup B where
  carrier := {x | AS x = 0}
  zero_mem' := by simp [AS]
  add_mem' := by
    intro x y hx hy
    change AS x = 0 at hx
    change AS y = 0 at hy
    change AS (x+y) = 0
    rw [AS_add h₂,hx,hy,zero_add]
  neg_mem' := by
    intro x hx
    change AS x = 0 at hx
    change AS (-x) = 0
    rw [← zero_sub, AS_sub h₂,hx,sub_zero]
    simp [AS]

def columns (h₂ : (2:B) = 0) (O : B × B →+ W) (I J : B) :
    (bits h₂ × bits h₂ × bits h₂) →+ W where
  toFun z := O (I*z.1.val+z.2.1.val, J*z.1.val+z.2.2.val)
  map_zero' := by
    change O (I*0+0,J*0+0) = 0
    simpa only [mul_zero, add_zero] using (show O ((0,0) : B × B) = 0 from map_zero O)
  map_add' := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    rw [← map_add]
    apply congrArg O
    ext <;> simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add] <;> ring

/-- The rank 3(g-1) check stated as a cardinality identity.
The three constant directions must vanish, including the center column. -/
theorem rigid_of_rank [Finite B] [Finite W] [Nontrivial B] (h₂ : (2:B) = 0)
    (O : B × B →+ W) (I J : B)
    (hc : O (I,J) = 0) (hx : O (1,0) = 0) (hy : O (0,1) = 0)
    (rank : Nat.card (columns h₂ O I J).range * 8 = Nat.card (bits h₂)^3) :
    Rigid O I J := by
  let F := bits h₂
  let G := columns h₂ O I J
  let one : F := ⟨1,by change AS (1:B) = 0; simp [AS]⟩
  let C : Set F := {0,one}
  have hcard : Nat.card G.ker = 8 := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup G.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange G).toEquiv,
      Nat.card_prod, Nat.card_prod] at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := G.range))
    calc
      _ = _ := h.symm
      _ = Nat.card (bits h₂)^3 := by ring
      _ = _ := rank.symm
  have hz : G (one,0,0) = 0 := by
    change O (I*1+0,J*1+0) = 0
    simpa using hc
  have hu : G (0,one,0) = 0 := by
    change O (I*0+1,J*0+0) = 0
    simpa using hx
  have hv : G (0,0,one) = 0 := by
    change O (I*0+0,J*0+1) = 0
    simpa using hy
  have hker : (C ×ˢ C ×ˢ C) = (G.ker : Set (F × F × F)) := by
    apply Set.eq_of_subset_of_ncard_le
    · rintro ⟨e,u,v⟩ ⟨he,hu',hv'⟩
      change G (e,u,v) = 0
      rw [show (e,u,v) = (e,0,0)+(0,u,0)+(0,0,v) by ext <;> simp, map_add, map_add]
      change e = 0 ∨ e = one at he
      change u = 0 ∨ u = one at hu'
      change v = 0 ∨ v = one at hv'
      rcases he with rfl|rfl <;> rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl <;>
        simp only [hz, hu, hv, show G (0,0,0) = 0 from map_zero G, zero_add]
    · have h01 : (0:F) ≠ one := fun h => zero_ne_one (congrArg Subtype.val h)
      have hC : C.ncard = 2 := Set.ncard_pair h01
      rw [Set.ncard_prod,Set.ncard_prod,hC]
      change Nat.card G.ker ≤ 2*(2*2)
      rw [hcard]
    · apply Set.finite_of_ncard_ne_zero
      change Nat.card G.ker ≠ 0
      rw [hcard]
      decide
  intro e u v he hu' hv' h
  have hm : ((⟨e,he⟩:F),(⟨u,hu'⟩:F),(⟨v,hv'⟩:F)) ∈ C ×ˢ C ×ˢ C := by
    rw [hker]
    exact h
  have cons (a : F) (ha : a ∈ C) : Constant a.val := by
    change a = 0 ∨ a = one at ha
    rcases ha with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact ⟨cons _ hm.1,cons _ hm.2.1,cons _ hm.2.2⟩

end FirstPrimes.BinarySync
