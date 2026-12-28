import FirstPrimes.BinaryPeriod

namespace FirstPrimes.ParityIsolation
open FirstPrimes.BinaryPeriod Finset
variable {n : ℕ} [NeZero n] {ι : Type} [DecidableEq ι]

def spike (x : ZMod n) : F := if x = 0 then 1 else 0

def bit (x : ZMod n) : F := x.val

omit [NeZero n] in
theorem natBit (o : Odd n) : (n:F) = 1 := by
  obtain ⟨b,rfl⟩ := o
  push_cast
  rw [show (2:F)=0 by decide];ring

theorem step [Fact (1<n)] (o : Odd n) (x : ZMod n) :
    bit x + bit (x+1) = 1+spike (x+1) := by
  have h := x.val_lt
  unfold bit spike
  simp only [← ZMod.val_eq_zero (x+1),ZMod.val_add,ZMod.val_one]
  by_cases e : x.val+1=n
  · have eq : (x.val:F)+1 = 1 := by rw [← Nat.cast_one (R:=F),← Nat.cast_add,e,natBit o,Nat.cast_one]
    rw [e,Nat.mod_self,if_pos rfl,Nat.cast_zero,add_zero,CharTwo.add_self_eq_zero]
    exact add_right_cancel (eq.trans (zero_add _).symm)
  · rw [Nat.mod_eq_of_lt (by omega),if_neg (by omega),Nat.cast_add,Nat.cast_one,
      ← add_assoc,CharTwo.add_self_eq_zero,zero_add,add_zero]

theorem reverse (o : Odd n) (x : ZMod n) : bit (-x) = bit x + (1+spike x) := by
  by_cases e : x=0
  · simp [e,bit,spike,CharTwo.add_self_eq_zero]
  letI : NeZero x := ⟨e⟩
  rw [bit,bit,spike,if_neg e,add_zero,ZMod.val_neg_of_ne_zero,Nat.cast_sub x.val_lt.le,
    natBit o,CharTwo.sub_eq_add,add_comm]

def diff (w : ι → ℕ) (s : Finset ι) (f : ZMod n → F) (x : ZMod n) :=
  ∑ t ∈ s.powerset, f (x + ↑(∑ i ∈ t, w i))

omit [NeZero n] in
theorem split (w : ι → ℕ) {s : Finset ι} {i : ι} (hi : i ∉ s) (f : ZMod n → F) (x : ZMod n) :
    diff w (insert i s) f x = diff w s (fun y => f y + f (y+(w i:ZMod n))) x := by
  unfold diff
  rw [sum_powerset_insert hi,sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [sum_insert (fun h => hi (mem_powerset.mp ht h)),Nat.cast_add,add_comm (↑(w i):ZMod n),add_assoc]

omit [NeZero n] in
theorem kill (w : ι → ℕ) {s : Finset ι} (hs : s.Nonempty) (a : F) (x : ZMod n) :
    diff w s (fun _ => a) x = 0 := by
  obtain ⟨i,hi⟩ := hs
  rw [← insert_erase hi,split _ (notMem_erase _ _)]
  simp [diff,CharTwo.add_self_eq_zero]

omit [NeZero n] [DecidableEq ι] in
theorem no_wrap (w : ι → ℕ) (pos : ∀ i, 0 < w i) (s : Finset ι) (a : ℕ)
    (lt : a + ∑ i ∈ s, w i < n) :
    diff w s spike (a:ZMod n) = if a=0 then 1 else 0 := by
  unfold diff
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset s))]
  · simp only [sum_empty,Nat.cast_zero,add_zero,spike,← ZMod.val_eq_zero,ZMod.val_natCast,
      Nat.mod_eq_of_lt (show a<n by omega)]
  · intro t ht ne
    have u := sum_le_sum_of_subset (f:=w) (mem_powerset.mp ht)
    have p : 0 < ∑ i ∈ t, w i := sum_pos (fun i _ => pos i) (nonempty_iff_ne_empty.mpr ne)
    rw [spike,← Nat.cast_add,if_neg]
    rw [← ZMod.val_eq_zero,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega

omit [NeZero n] [DecidableEq ι] in
theorem total (w : ι → ℕ) (s : Finset ι) (f : ι → ZMod n → F) (x : ZMod n) :
    diff w s (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, diff w s (f i) x := by
  unfold diff
  rw [sum_comm]

omit [NeZero n] in
theorem contribution (w : ι → ℕ) (pos : ∀ i, 0 < w i) {s : Finset ι}
    (size : 1 < s.card) (lt : ∑ i ∈ s, w i < n) (i : ι) (hi : i ∈ s)
    (f : ZMod n → F) (h : ∀ x, f x + f (x+(w i:ZMod n)) = 1+spike (x+(w i:ZMod n)))
    (a : ℕ) (ha : a ≤ w i) :
    diff w s f (-(a:ZMod n)) = if a=w i then 1 else 0 := by
  have ne : (s.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi];omega)
  rw [← insert_erase hi,split _ (notMem_erase _ _)]
  simp_rw [h]
  have shift (x : ZMod n) : diff w (s.erase i) (fun y => 1+spike (y+(w i:ZMod n))) x =
      diff w (s.erase i) (fun _ => 1) x + diff w (s.erase i) spike (x+(w i:ZMod n)) := by
    unfold diff
    rw [sum_add_distrib]
    congr 1
    apply sum_congr rfl
    exact fun t _ => by rw [add_right_comm]
  rw [shift,kill _ ne,zero_add,neg_add_eq_sub,← Nat.cast_sub ha,no_wrap w pos _ _ (by
    have := sum_erase_add s w hi;omega)]
  simp [Nat.sub_eq_zero_iff_le,le_iff_eq_or_lt,show ¬ w i < a by omega,eq_comm]

omit [NeZero n] in
theorem impossible (w : ι → ℕ) (pos : ∀ i, 0 < w i) (inj : Function.Injective w)
    (s : Finset ι) (size : 1 < s.card) (lt : ∑ i ∈ s, w i < n)
    (f : ι → ZMod n → F) (h : ∀ i x, f i x + f i (x+(w i:ZMod n)) = 1+spike (x+(w i:ZMod n)))
    (c : F) (rel : ∀ x, ∑ i ∈ s, f i x = c*(1+spike x)) : False := by
  have ne : s.Nonempty := card_pos.mp (by omega)
  have e (x : ZMod n) : ∑ i ∈ s, diff w s (f i) x = c * diff w s spike x := by
    rw [← total]
    simp_rw [rel]
    unfold diff
    simp only [mul_add,mul_one,sum_add_distrib]
    rw [show (∑ _t ∈ s.powerset, c) = 0 from kill w ne c x,zero_add,mul_sum]
  have z := e (-(↑(0:ℕ)))
  rw [sum_eq_zero (fun i hi => (contribution w pos size lt i hi _ (h i) 0 (Nat.zero_le _)).trans
    (if_neg (pos i).ne)),Nat.cast_zero,neg_zero,← Nat.cast_zero (R:=ZMod n),no_wrap w pos s 0 (by simpa),if_pos rfl,mul_one] at z
  obtain ⟨j,hj,mn⟩ := exists_min_image s w ne
  have y := e (-(↑(w j)))
  rw [← z,zero_mul,sum_eq_single_of_mem j hj (fun i hi ne =>
    (contribution w pos size lt i hi _ (h i) (w j) (mn i hi)).trans (if_neg (fun eq => ne (inj eq.symm)))),
    contribution w pos size lt j hj _ (h j) (w j) le_rfl,if_pos rfl] at y
  exact one_ne_zero y

theorem signed [Fact (1<n)] (o : Odd n) (w : ι → ℕ) (pos : ∀ i, 0 < w i)
    (inj : Function.Injective w) (s : Finset ι) (size : 1 < s.card)
    (lt : ∑ i ∈ s, w i < n) (a : ι → ZMod n)
    (inv : ∀ i, a i*w i = 1 ∨ a i*w i = -1)
    (rel : ∀ x, ∑ i ∈ s, bit (a i*x) = 0) : False := by
  have aux (i : ι) : ∃ u : ZMod n, ∃ c : F, u*w i = 1 ∧
      ∀ x, bit (u*x) = bit (a i*x) + c*(1+spike x) := by
    rcases inv i with h|h
    · exact ⟨a i,0,h,by simp⟩
    · have un : IsUnit (a i) := isUnit_of_mul_isUnit_left (y:=(w i:ZMod n)) (by rw [h];simp)
      refine ⟨-a i,1,by rw [neg_mul,h,neg_neg],?_⟩
      intro x
      rw [neg_mul,reverse o,one_mul]
      simp only [spike,un.mul_right_eq_zero]
  choose u c hu he using aux
  refine impossible w pos inj s size lt (fun i x => bit (u i*x)) ?_ (∑ i ∈ s, c i) ?_
  · intro i x
    have un : IsUnit (u i) := isUnit_of_mul_isUnit_left (y:=(w i:ZMod n)) (by rw [hu i];simp)
    have e := step o (u i*x)
    dsimp only
    rw [mul_add,hu i,e]
    conv_lhs => arg 2; arg 1; rw [← hu i,← mul_add]
    simp only [spike,un.mul_right_eq_zero]
  · intro x
    simp_rw [he]
    rw [sum_add_distrib,rel,zero_add,sum_mul]

end FirstPrimes.ParityIsolation
