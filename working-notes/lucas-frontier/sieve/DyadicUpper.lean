import Dyadic

/-! A dyadic inverse detects every strict nonempty prefix, including
those above one third. No primality assumption on the modulus. -/

namespace FirstPrimes.Dyadic
open Finset PrefixTranspose
variable {p D k u v j L : ℕ}

def fold (z : ZMod p) : ℕ := min z.val (p-z.val)

theorem fold_low (z : ZMod p) : 2*fold z ≤ p := by
  unfold fold
  omega

theorem fold_alt [NeZero p] (z : ZMod p) : (fold z : ZMod p) = z ∨ (fold z : ZMod p) = -z := by
  unfold fold
  rcases le_total z.val (p-z.val) with h|h
  · left
    rw [min_eq_left h, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right h, Nat.cast_sub z.val_lt.le, ZMod.natCast_self, zero_sub,
      ZMod.natCast_zmod_val]

theorem fold_middle [NeZero p] (z : ZMod p) :
    middle p (fold z) = middle p z.val := by
  have h := z.val_lt
  unfold fold middle
  split_ifs <;> first | rfl | omega

theorem fold_injective [NeZero p] {a b : ZMod p} (hi : b*a=1)
    (hu : 2*u ≤ p) (hv : 2*v ≤ p) (h : fold (a*(u : ZMod p)) = fold (a*(v : ZMod p))) :
    u=v := by
  have pp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne _)
  have hs (x : ℕ) : b * (fold (a*(x : ZMod p)) : ZMod p) = x ∨ b * (fold (a*(x : ZMod p)) : ZMod p) = -(x : ZMod p) := by
    rcases fold_alt (a*(x : ZMod p)) with hx|hx
    · left
      rw [hx, ← mul_assoc, hi, one_mul]
    · right
      rw [hx, mul_neg, ← mul_assoc, hi, one_mul]
  have hu' := hs u
  rw [h] at hu'
  have hv' := hs v
  have heq : (u : ZMod p) = v ∨ (u : ZMod p) + v = 0 := by
    rcases hu' with hu'|hu' <;> rcases hv' with hv'|hv'
    · exact Or.inl (hu'.symm.trans hv')
    · exact Or.inr (eq_neg_iff_add_eq_zero.mp (hu'.symm.trans hv'))
    · exact Or.inr (neg_eq_iff_add_eq_zero.mp (hu'.symm.trans hv'))
    · exact Or.inl (neg_injective (hu'.symm.trans hv'))
  rcases heq with heq|heq
  · have H := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (show u<p by omega), ZMod.val_natCast_of_lt (show v<p by omega)] at H
    exact H
  · rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at heq
    by_cases hpos : 0 < u+v
    · have := Nat.le_of_dvd hpos heq
      omega
    omega

theorem permute_sum [NeZero p] (S : Finset ℕ) (a b : ZMod p) (hi : b*a=1)
    (lo : ∀ j ∈ S, 2*j ≤ p) (cl : ∀ j ∈ S, fold (a*(j : ZMod p)) ∈ S) :
    ∑ j ∈ S, middle p (a*(j : ZMod p)).val = ∑ j ∈ S, middle p j := by
  let f (j : ℕ) := fold (a*(j : ZMod p))
  have hinj : Set.InjOn f ↑S := by
    intro x hx y hy h
    exact fold_injective hi (lo x hx) (lo y hy) h
  have he : S.image f = S := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact cl y hy
    · rw [card_image_of_injOn hinj]
  conv => rhs; rw [← he]
  rw [sum_image hinj]
  apply sum_congr rfl
  intro x _
  exact (fold_middle _).symm

theorem all_pairs [NeZero p] (a b : ZMod p) (hi : b*a=1) :
    ∑ j ∈ Ico 1 (p/2+1), middle p (a*(j : ZMod p)).val =
      ∑ j ∈ Ico 1 (p/2+1), middle p j := by
  apply permute_sum _ _ _ hi
  · intro j hj
    rw [mem_Ico] at hj
    omega
  intro j hj
  rw [mem_Ico] at hj ⊢
  have h := fold_low (a*(j : ZMod p))
  have hf : fold (a*(j : ZMod p)) ≠ 0 := by
    intro heq
    have he : fold (a*(j : ZMod p)) = fold (a*((0 : ℕ) : ZMod p)) := by rw [heq]; simp [fold]
    have := fold_injective hi (by omega) (by omega) he
    omega
  omega

theorem preserve_odd (D : ℕ) [NeZero D] (hp : p.Coprime (4*D)) (j : ℕ) (hj : j%2=1) :
    fold (-((p : ZMod (4*D))⁻¹) * (j : ZMod (4*D))) % 2 = 1 := by
  let z := -((p : ZMod (4*D))⁻¹) * (j : ZMod (4*D))
  have he : (p : ZMod (4*D)) * z + j = 0 := by
    unfold z
    rw [← mul_assoc, mul_neg, ZMod.coe_mul_inv_eq_one p hp, neg_mul, one_mul, neg_add_cancel]
  have hd : 4*D ∣ p*z.val+j := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact he
  have hv : 2 ∣ p*z.val+j := dvd_trans (by omega) hd
  have hz : z.val%2=1 := by
    by_contra! bad
    have : 2 ∣ p*z.val := dvd_mul_of_dvd_right (by omega) p
    omega
  change fold z % 2 = 1
  have := z.val_lt
  unfold fold
  omega

/-- The odd positions 1,3,...,2D−1 represent all odd classes modulo 4D
up to sign. Multiplication by -1/p permutes them. -/
theorem odd_block [NeZero D] (hp : p.Coprime (4*D)) :
    ∑ j ∈ range D, pattern p (4*D) (2*j+1) =
      ∑ j ∈ range D, middle (4*D) (2*j+1) := by
  let S := (range D).image (fun i => 2*i+1)
  have hs (j : ℕ) : j ∈ S ↔ j < 2*D ∧ j%2=1 := by
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      rw [mem_range] at hi
      omega
    · intro h
      exact mem_image.mpr ⟨j/2, mem_range.mpr (by omega), by omega⟩
  let a := -((p : ZMod (4*D))⁻¹)
  have hi : -(p : ZMod (4*D)) * a = 1 := by
    unfold a
    rw [neg_mul_neg, ZMod.coe_mul_inv_eq_one p hp]
  have h := permute_sum S _ _ hi (by
    intro j hj
    have := (hs j).mp hj
    omega) (by
    intro j hj
    apply (hs _).mpr
    have hf : fold (a*(j : ZMod (4*D))) % 2 = 1 := preserve_odd D hp j ((hs j).mp hj).2
    have hb := fold_low (a*(j : ZMod (4*D)))
    omega)
  have inj : Set.InjOn (fun i : ℕ => 2*i+1) ↑(range D) := by
    intro i _ j _ e
    dsimp at e
    omega
  unfold S at h
  rw [sum_image inj, sum_image inj] at h
  exact h

theorem complement_block [NeZero D] (hp : p.Coprime (4*D)) (hD : ¬3 ∣ D) :
    ∑ j ∈ range D, (pattern p (4*D) (2*j+1) + 1) = 1 := by
  rw [sum_add_distrib, odd_block hp, ← sum_add_distrib]
  let N := (4*D+3)/6
  have odd : N%2=1 := by unfold N; omega
  have cut : (range D).filter (fun j => 6*j+3 ≤ 4*D) = range N := by
    ext x
    simp only [mem_filter, mem_range]
    unfold N
    omega
  have vv : (N : ZMod 2) = 1 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast, odd]
    decide
  calc
    _ = ∑ j ∈ range D, if 6*j+3 ≤ 4*D then (1 : ZMod 2) else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      unfold middle
      split_ifs <;> first | decide | omega
    _ = 1 := by rw [sum_boole, cut, card_range, vv]

theorem odd_blocks [NeZero D] (hp : p.Coprime (4*D)) (hD : ¬3 ∣ D)
    (m : ℕ) (hm : Odd m) :
    ∑ j ∈ range (D*m), (pattern p (4*D) (2*j+1) + 1) = 1 := by
  let f (j : ℕ) := pattern p (4*D) (2*j+1) + 1
  have shift (j : ℕ) : f (2*D+j) = f j := by
    unfold f
    rw [show 2*(2*D+j)+1 = 4*D+(2*j+1) by omega, pattern_period p (dvd_refl _)]
  have double : ∑ j ∈ range (2*D), f j = 0 := by
    rw [two_mul, sum_range_add]
    have reflected : (∑ j ∈ range D, f (D+j)) = ∑ j ∈ range D, f j := by
      rw [← sum_range_reflect f D]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      unfold f
      rw [pattern_symm (v := 2*(D-1-j)+1) (by
        rw [show 2*(D+j)+1+(2*(D-1-j)+1) = 4*D by omega])]
    rw [reflected]
    have aux : ∀ x : ZMod 2, x+x=0 := by decide
    exact aux _
  change ∑ j ∈ range (D*m), f j = 1
  obtain ⟨k,rfl⟩ := hm
  induction k with
  | zero =>
    simpa [f] using complement_block hp hD
  | succ k ih =>
    rw [show D*(2*(k+1)+1) = 2*D+D*(2*k+1) by ring, sum_range_add, double, zero_add]
    simpa only [shift] using ih

/-- The upper-tail position j corresponds to x=p−2j. An inverse 2D
multiplier on j is a negative inverse 4D multiplier on x. -/
theorem odd_position [NeZero p] [NeZero D] (cp : p.Coprime (4*D)) (hD : ¬3 ∣ 4*D)
    (hj : 2*j < p) (low : p < 3*j) :
    middle p ((((2*D : ℕ) : ZMod p)⁻¹ * j).val) = pattern p (4*D) (p-2*j) := by
  let z := (((2*D : ℕ) : ZMod p)⁻¹ * j)
  change middle p z.val = _
  rw [← middle_neg z]
  apply transfer cp hD (by omega) (ZMod.val_lt _)
  have cp' : (2*D).Coprime p := by
    have := cp.symm
    rw [show 4*D = 2*(2*D) by omega, Nat.coprime_mul_iff_left] at this
    exact this.2
  have hc : ((4*D : ℕ) : ZMod p) * (-z) = ((p-2*j : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega : 2*j ≤ p), ZMod.natCast_self, zero_sub, Nat.cast_mul 2 j,
        show 4*D = 2*(2*D) by omega, Nat.cast_mul, mul_neg, mul_assoc]
    unfold z
    rw [← mul_assoc ((2*D : ℕ) : ZMod p), ZMod.coe_mul_inv_eq_one _ cp', one_mul]
  rw [← ZMod.natCast_zmod_val (-z), ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hc
  by_cases hz : 0 < j
  · rw [Nat.mod_eq_of_lt (show p-2*j < p by omega)] at hc
    exact hc
  omega

theorem tail_change [NeZero p] [NeZero D] (cp : p.Coprime (4*D)) (hD : ¬3 ∣ 4*D)
    (ho : Odd p) (hk : p/3 ≤ k) (hu : k < p/2) (m : ℕ) (hm : Odd m)
    (he : p/2-k = D*m) :
    ∑ j ∈ Ico (k+1) (p/2+1),
      (middle p ((((2*D : ℕ) : ZMod p)⁻¹ * j).val) + middle p j) = 1 := by
  have hn : ¬3 ∣ D := fun h => hD (dvd_mul_of_dvd_right h 4)
  rw [← odd_blocks cp hn m hm, ← he]
  rw [Nat.odd_iff] at ho
  apply sum_bij (fun j _ => p/2-j)
  · intro j hj
    rw [mem_Ico] at hj
    rw [mem_range]
    omega
  · intro i hi j hj e
    rw [mem_Ico] at hi hj
    omega
  · intro j hj
    rw [mem_range] at hj
    exact ⟨p/2-j, mem_Ico.mpr (by omega), by omega⟩
  · intro j hj
    rw [mem_Ico] at hj
    have h : middle p j = 1 := if_pos (by omega)
    rw [h, odd_position cp hD (by omega) (by omega), show p-2*j = 2*(p/2-j)+1 by omega]

/-- For any odd modulus p, among all nonempty proper prefixes one of
the inverse powers of two of denominator below p changes the parity.
All integer positions are included, regardless of coprimality to p. -/
theorem dyadic_separates (hp : Odd p) (hk : 0 < k) (hu : k < p/2) :
    ∃ i : ℕ, 2^i < p ∧
      (∑ j ∈ Ico 1 (k+1), middle p ((((2^i : ℕ) : ZMod p)⁻¹ * j).val)) ≠
      ∑ j ∈ Ico 1 (k+1), middle p j := by
  haveI : NeZero p := ⟨by omega⟩
  by_cases low : 3*k < p
  · obtain ⟨i,hi,hs⟩ := dyadic_lower_separates hp hk low
    exact ⟨i, by omega, hs⟩
  obtain ⟨i,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (show p/2 - k ≠ 0 by omega)
  have hi := Nat.le_of_dvd (by omega : 0 < p/2-k) (show 2^i ∣ p/2-k from ⟨_,he⟩)
  refine ⟨i+1,by rw [pow_succ]; omega,?_⟩
  intro same
  have cp := Nat.coprime_two_right.mpr hp
  have h := all_pairs _ _ (ZMod.coe_mul_inv_eq_one _ (cp.pow_right (i+1)).symm)
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ k+1) (by omega : k+1 ≤ p/2+1),
      ← sum_Ico_consecutive (middle p) (by omega : 1 ≤ k+1) (by omega : k+1 ≤ p/2+1),
      same] at h
  replace h := add_left_cancel h
  rw [pow_succ'] at h
  have cp' : p.Coprime (4*2^i) := by
    rw [show 4*2^i = 2^(i+2) by rw [pow_add]; ring]
    exact cp.pow_right _
  have hd' : ¬3 ∣ 4*2^i := by
    rw [show 4*2^i = 2^(i+2) by rw [pow_add]; ring]
    exact no_three _
  have t := tail_change cp' hd' hp (by omega : p/3 ≤ k) hu m hm he
  have aux : ∀ x : ZMod 2, x+x=0 := by decide
  rw [sum_add_distrib, h, aux] at t
  exact zero_ne_one t

end FirstPrimes.Dyadic
#print axioms FirstPrimes.Dyadic.odd_block
#print axioms FirstPrimes.Dyadic.tail_change
#print axioms FirstPrimes.Dyadic.dyadic_separates
