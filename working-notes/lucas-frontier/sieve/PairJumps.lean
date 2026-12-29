import PairRecovery

/-! Column differences determine the rank. The variable j here is a column
number after grouping by floor(p*y/s), not a position of the unknown X. -/
namespace FirstPrimes.PairSpan
open Finset
variable {p s x y j : ℕ}

def column (p : ℕ) (F : ℕ → Bit) (j x : ℕ) : Bit :=
  F x + (j : Bit) + if p ≤ x+j then 1 else 0

theorem compress (hs : 0<s) :
    stepBit p s x y = if p ≤ x + p*y/s then 1 else 0 := by
  unfold stepBit
  rw [add_comm x (p*y/s), ← Nat.add_mul_div_right _ _ hs]
  simp only [Nat.le_div_iff_mul_le hs,mul_comm x s,add_comm (p*y)]

theorem jump (F : ℕ → Bit) (x j : ℕ) :
    column p F j x + column p F (j+1) x = 1 + if x+j+1=p then 1 else 0 := by
  unfold column
  rw [Nat.cast_add,Nat.cast_one]
  by_cases a : p≤x+j
  · rw [if_pos a,if_pos (by omega : p≤x+(j+1)),if_neg (by omega : x+j+1≠p)]
    linear_combination twice (F x) + twice (j:Bit) + twice 1
  · rw [if_neg a]
    by_cases e : x+j+1=p
    · rw [if_pos e,if_pos (by omega : p≤x+(j+1))]
      linear_combination twice (F x) + twice (j:Bit)
    · rw [if_neg e,if_neg (by omega : ¬p≤x+(j+1))]
      linear_combination twice (F x) + twice (j:Bit)

theorem jump_test (F : ℕ → Bit) (I : Finset ℕ) (hj : j<p)
    (a : (∑ i ∈ I, column p F j i)=0) (b : (∑ i ∈ I, column p F (j+1) i)=0) :
    (if p-(j+1) ∈ I then (1:Bit) else 0) = (I.card:Bit) := by
  have h := congrArg₂ (· + ·) a b
  dsimp only at h
  rw [← sum_add_distrib] at h
  have eq (i : ℕ) : i+j+1=p ↔ p-(j+1)=i := by omega
  simp only [jump,eq,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq,add_zero] at h
  linear_combination h - twice (I.card:Bit)

/-- All p column classes available. A relation among any proper subset of
the p rows is impossible. Includes the ordinary table with arbitrary offset. -/
theorem compressed_rank (op : Odd p) (F : ℕ → Bit) (I : Finset ℕ)
    (small : I.card<p) (nonempty : I.Nonempty) (bound : ∀ i ∈ I, i<p) :
    ¬ ∀ j<p, (∑ i ∈ I, column p F j i)=0 := by
  intro h
  have test (i : ℕ) (lo : 0 < i) (hi : i<p) :
      (if i ∈ I then (1:Bit) else 0) = (I.card:Bit) := by
    have e := jump_test F I (j:=p-(i+1)) (by omega) (h _ (by omega)) (h _ (by omega))
    rwa [show p-(p-(i+1)+1)=i by omega] at e
  by_cases z : (I.card:Bit)=0
  · have sub : I ⊆ {0} := by
      intro i hi
      rw [mem_singleton]
      by_contra bad
      have := test i (by omega) (bound i hi)
      rw [if_pos hi,z] at this
      exact one_ne_zero this
    have le := card_le_card sub
    rw [card_singleton] at le
    have pos := card_pos.mpr nonempty
    rw [show I.card=1 by omega,Nat.cast_one] at z
    exact one_ne_zero z
  · have sub : (range p).erase 0 ⊆ I := by
      intro i hi
      obtain ⟨ne,lt⟩ := mem_erase.mp hi
      by_contra bad
      have e := test i (by omega) (mem_range.mp lt)
      rw [if_neg bad] at e
      exact z e.symm
    have le := card_le_card sub
    rw [card_erase_of_mem (mem_range.mpr (by omega : 0<p)),card_range] at le
    apply z
    rw [← ZMod.natCast_mod _ 2,show I.card % 2 = 0 by obtain ⟨n,hp⟩ := op;omega,Nat.cast_zero]

#print axioms compress
#print axioms compressed_rank

theorem floor_weight (op : Odd p) (os : Odd s) (i : ℕ) (hi : i<p) :
    ((s*i/p:ℕ):Bit) = weight p s i := by
  have ec (n : ℕ) (o : Odd n) : (n:Bit) = 1 := by
    rw [← ZMod.natCast_mod _ 2,Nat.odd_iff.mp o,Nat.cast_one]
  have div := congrArg (fun k : ℕ => (k:Bit)) (Nat.mod_add_div (s*i) p)
  simp only [Nat.cast_add,Nat.cast_mul,ec p op,ec s os,one_mul] at div
  rw [weight,rem,rem,Nat.mod_eq_of_lt hi,mul_comm i s]
  linear_combination div - twice ((s*i%p:ℕ):Bit)

/-- For s=p+2 and shift +2, row 1 and the final column class are missing.
The initial column has odd sum on the rows 2 through p-1. -/
theorem twin_rank (hp : 2<p) (op : Odd p) (os : Odd s) (co : s.Coprime p)
    (twin : s=p+2) (I : Finset ℕ) (nonempty : I.Nonempty)
    (bound : ∀ i ∈ I, i<p ∧ i≠1) :
    ¬ ∀ j<p-1, (∑ i ∈ I, column p (weight p s) j i)=0 := by
  intro h
  have test (i : ℕ) (lo : 1 < i) (hi : i<p) :
      (if i ∈ I then (1:Bit) else 0) = (I.card:Bit) := by
    have e := jump_test (weight p s) I (j:=p-(i+1)) (by omega) (h _ (by omega)) (h _ (by omega))
    rwa [show p-(p-(i+1)+1)=i by omega] at e
  by_cases z : (I.card:Bit)=0
  · have sub : I ⊆ {0} := by
      intro i hi
      rw [mem_singleton]
      have hh := bound i hi
      by_contra bad
      have := test i (by omega) hh.1
      rw [if_pos hi,z] at this
      exact one_ne_zero this
    have le := card_le_card sub
    rw [card_singleton] at le
    have pos := card_pos.mpr nonempty
    rw [show I.card=1 by omega,Nat.cast_one] at z
    exact one_ne_zero z
  have eq : I.erase 0 = ((range p).erase 0).erase 1 := by
    ext i
    simp only [mem_erase,mem_range]
    constructor
    · intro ⟨ne,hi⟩
      exact ⟨(bound i hi).2,ne,(bound i hi).1⟩
    · intro ⟨ne,ne',lt⟩
      refine ⟨ne',?_⟩
      by_contra bad
      have e := test i (by omega) lt
      rw [if_neg bad] at e
      exact z e.symm
  have f0 : weight p s 0=0 := by simp [weight,rem]
  have f1 : weight p s 1=1 := by
    rw [← floor_weight op os _ (by omega),mul_one,Nat.div_eq_of_lt_le
      (by omega : 1*p≤s) (by omega : s<(1+1)*p),Nat.cast_one]
  have q := sum_erase_add ((range p).erase 0) (weight p s)
    (mem_erase.mpr ⟨(by decide : (1:ℕ)≠0),mem_range.mpr (by omega : 1<p)⟩)
  rw [← eq,f1,total_weight op co] at q
  have initial : ∑ i ∈ I, weight p s i = 0 := by
    rw [← h 0 (by omega)]
    apply sum_congr rfl
    intro i hi
    simp [column,not_le.mpr (bound i hi).1]
  have e : ∑ i ∈ I.erase 0, weight p s i = 0 := by
    by_cases m : 0 ∈ I
    · have u := sum_erase_add I (weight p s) m
      rwa [f0,add_zero,initial] at u
    · rwa [erase_eq_of_notMem m]
  rw [e,zero_add] at q
  exact one_ne_zero q

#print axioms twin_rank
end FirstPrimes.PairSpan
