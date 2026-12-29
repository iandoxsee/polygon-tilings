import PeriodicGap
/-! Membership in the original interval is exactly membership in the
list of offsets used for each discrete column. -/
namespace FirstPrimes.PeriodicFilter.Column

lemma interval (i q y k l r : ℤ) (hq : 0<q)
    (ll : -k≤ y+l*q) (ll' : y+l*q-q < -k)
    (rr : y+r*q ≤ k) (rr' : k < y+r*q+q) :
    |y+i*q| ≤ k ↔ l ≤ i ∧ i ≤ r := by
  rw [abs_le]
  constructor
  · intro e
    constructor
    · by_contra! not
      have h := mul_le_mul_of_nonneg_right (by omega : i≤ l-1) hq.le
      rw [sub_mul,one_mul] at h
      omega
    · by_contra! not
      have h := mul_le_mul_of_nonneg_right (by omega : r+1≤ i) hq.le
      rw [add_mul,one_mul] at h
      omega
  · rintro ⟨hi,hj⟩
    have s := mul_le_mul_of_nonneg_right hi hq.le
    have t := mul_le_mul_of_nonneg_right hj hq.le
    omega

theorem positions (C : Column) (i y : ℤ) (b : ℕ)
    (ht : C.t≤b) (lo : 1≤ y) (hi : y≤(b:ℤ)) :
    |y+i*(2*b+1)| ≤ C.cutoff b ↔
      0≤ i+↑(C.len y/2) ∧ i+↑(C.len y/2)<↑(C.len y) := by
  have rep (l r : ℤ) (ll : -(C.cutoff b)≤ y+l*(2*b+1)) (ll' : y+l*(2*b+1)-(2*b+1)< -(C.cutoff b))
      (rr : y+r*(2*b+1) ≤ C.cutoff b) (rr' : C.cutoff b < y+r*(2*b+1)+(2*b+1)) :
      |y+i*(2*b+1)| ≤ C.cutoff b ↔ l ≤ i ∧ i ≤ r :=
    interval i _ _ _ l r (by omega) ll ll' rr rr'
  by_cases e : y≤C.t
  · rw [rep (-↑C.m) (↑C.m)]
    · simp only [len,if_pos e];omega
    all_goals unfold cutoff; try rw [neg_mul]
    all_goals split <;> omega
  cases h : C.upper
  · rw [rep (-↑C.m) (↑C.m-1)]
    · simp only [len,if_neg e,base,h,Bool.false_eq_true,if_false];omega
    all_goals simp only [cutoff,h,neg_mul,sub_mul,one_mul,Bool.false_eq_true,if_false];omega
  · rw [rep (-↑C.m-1) (↑C.m)]
    · simp only [len,if_neg e,base,h,if_true];omega
    all_goals simp only [cutoff,h,neg_mul,sub_mul,one_mul,if_true];omega

#print axioms positions
end FirstPrimes.PeriodicFilter.Column
