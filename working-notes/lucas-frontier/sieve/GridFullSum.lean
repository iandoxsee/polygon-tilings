import GridProjection

/-! The unfiltered half-period sum, including nonunit and zero multipliers.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset

/-- A full pair of consecutive positions has odd total. -/
lemma sumConsecutive (K : Type*) [Field K] [CharP K 2] (n : ℕ) :
    (∑ j ∈ range n, (↑(j+1) : K)) = ↑((n+1)/2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|m
    · simp
    · simp
    · rw [sum_range_succ,sum_range_succ,ih m (by omega)]
      rw [show (m+1+1+1)/2 = (m+1)/2+1 by omega]
      rw [Nat.cast_add (m+1),Nat.cast_add ((m+1)/2),Nat.cast_one]
      rw [add_assoc, ← add_assoc (↑(m+1) : K), CharTwo.add_self_eq_zero, zero_add]

/-- Opposite residues have the same folded magnitude. -/
lemma unrestrictedMirror (K : Type*) [Field K] {d : ℕ}
    (hd : 0 < d) (a i : ℕ) (hi : i ≤ d) :
    W K d (a*i%d) = W K d (a*(d-i)%d) := by
  have ht := Nat.mod_lt (a*i) hd
  have hu := Nat.mod_lt (a*(d-i)) hd
  have he : (a*i%d+a*(d-i)%d)%d=0 := by
    rw [Nat.add_mod_mod,Nat.mod_add_mod,← Nat.mul_add,Nat.add_sub_of_le hi]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
  unfold W
  congr 1
  by_cases h : a*i%d+a*(d-i)%d < d
  · rw [Nat.mod_eq_of_lt h] at he
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega

lemma halfFold {d g : ℕ} (ho : Odd d) (hg : Odd g) :
    foldCut d (g*d/2)=d/2 := by
  obtain ⟨b,rfl⟩ := hg
  have he : (2*b+1)*d/2 = b*d+d/2 := by rw [add_mul,one_mul,mul_assoc]; omega
  have hd := ho.pos
  have od := Nat.odd_iff.mp ho
  unfold foldCut
  rw [he,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (show d/2<d by omega)]
  omega

/-- An invertible multiplier permutes the nonzero residue pairs. -/
theorem fullUnitHalf (K : Type*) [Field K] [CharP K 2] {d b : ℕ}
    (ho : Odd d) (hc : d.Coprime b) :
    gridSum (fun j => W K d (b*j%d)) (d/2) = (↑((d+1)/4) : K) := by
  let S := Ico 1 (d/2+1)
  let f := fun j => min (b*j%d) (d-b*j%d)
  have hd := ho.pos
  have hod := Nat.odd_iff.mp ho
  have inside : S.image f ⊆ S := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have h := mem_Ico.mp hj
    have ht := Nat.mod_lt (b*j) hd
    have hn : b*j%d ≠ 0 := by
      intro eq
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0<j) (show j<d by omega)
        (hc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero eq))
    exact mem_Ico.mpr (by unfold f; omega)
  have inj : Set.InjOn f ↑S := by
    intro i hi j hj eq
    have h1 := mem_Ico.mp hi
    have h2 := mem_Ico.mp hj
    have e : b*i%d = b*j%d ∨ b*i%d+b*j%d=d := by
      have := Nat.mod_lt (b*i) hd
      have := Nat.mod_lt (b*j) hd
      unfold f at eq
      omega
    rcases e with e|e
    · exact (Nat.ModEq.cancel_left_of_coprime hc (show b*i ≡ b*j [MOD d] from e)).eq_of_lt_of_lt
        (by omega) (by omega)
    · have dv : d ∣ b*(i+j) := by
        apply Nat.dvd_of_mod_eq_zero
        rw [mul_add,Nat.add_mod,e,Nat.mod_self]
      exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < i + j) (show i + j < d by omega)
        (hc.dvd_of_dvd_mul_left dv)).elim
  have onto := eq_of_subset_of_card_le inside (card_image_iff.mpr inj).ge
  have HS := sum_image (f := fun j : ℕ => (j:K)) inj
  rw [onto] at HS
  have ht : (∑ j ∈ S, (j:K)) = (↑((d+1)/4) : K) := by
    unfold S
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel,show (d+1)/4=(d/2+1)/2 by omega]
    simpa only [add_comm 1] using sumConsecutive K (d/2)
  rw [ht] at HS
  unfold S at HS
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel] at HS
  simpa only [gridSum,W,f,add_comm 1] using HS.symm

theorem fullHalf (K : Type*) [Field K] [CharP K 2] {N : ℕ} (ho : Odd N) (a : ℕ) :
    gridSum (fun j => W K N (a*j%N)) (N/2) = (↑((N / N.gcd a + 1) / 4) : K) := by
  let g := N.gcd a
  let d := N/g
  let b := a/g
  have hc := Nat.coprime_two_left.mpr ho
  have hg : Odd g := Nat.coprime_two_left.mp (hc.of_dvd_right (Nat.gcd_dvd_left N a))
  have hd : Odd d := Nat.coprime_two_left.mp
    (hc.of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N a)))
  have hp : d.Coprime b := Nat.coprime_div_gcd_div_gcd hg.pos
  have dn : g*d=N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N a)
  have ba : g*b=a := Nat.mul_div_cancel' (Nat.gcd_dvd_right N a)
  have he : (fun j => W K N (a*j%N)) = (fun j => W K d (b*j%d)) := by
    funext j
    have eq := scaleW K hg d (b*j)
    rw [dn,← mul_assoc g b,ba] at eq
    exact eq
  have hfold := halfFold hd hg
  rw [dn] at hfold
  rw [he,prefixFold hd _ (by simp [W]) (by intro i; rw [Nat.mul_mod_mod])
    (unrestrictedMirror K hd.pos b), hfold]
  exact fullUnitHalf K hd hp

theorem fullHalfIco (K : Type*) [Field K] [CharP K 2] {N : ℕ} (ho : Odd N) (a : ℕ) :
    (∑ j ∈ Ico 1 (N/2+1), W K N (a*j%N)) = (↑((N / N.gcd a + 1) / 4) : K) := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simpa only [gridSum,add_comm 1] using fullHalf K ho a

end FirstPrimes.Spacing
