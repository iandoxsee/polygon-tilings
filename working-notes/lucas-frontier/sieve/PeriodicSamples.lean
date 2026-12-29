import PeriodicWord
/-! Arbitrary coprime sampling step and a block of consecutive samples. -/
namespace FirstPrimes.PeriodicFilter
open Finset

variable {a q L M : ℕ} {y z : ℤ}

lemma coprime_of_congr (h : y ≡ z [ZMOD (a:ℤ)]) (hy : a.Coprime y.natAbs) :
    a.Coprime z.natAbs := by
  apply Nat.coprime_of_dvd
  intro t pt ta tz
  have hz : z ≡ 0 [ZMOD (t:ℤ)] := Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr tz)
  have eq := (h.of_dvd (Int.natCast_dvd_natCast.mpr ta)).trans hz
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨t,pt,ta,Int.natCast_dvd.mp (Int.modEq_zero_iff_dvd.mp eq)⟩) hy

lemma congr_unit (h : y ≡ z [ZMOD (a:ℤ)]) : unitBit a y = unitBit a z := by
  have he : a.Coprime y.natAbs ↔ a.Coprime z.natAbs :=
    ⟨coprime_of_congr h,coprime_of_congr h.symm⟩
  simp only [unitBit,he]

lemma scaled_unit (cp : a.Coprime q) (y : ℤ) : unitBit a (y*q) = unitBit a y := by
  simp only [unitBit,Int.natAbs_mul,Int.natAbs_natCast,Nat.coprime_mul_iff_right]
  exact if_congr (and_iff_left cp) rfl rfl

/-- Each window is a list of consecutive translates centered as in §3. -/
def samples (a q L : ℕ) (y : ℤ) : Bit :=
  ∑ i ∈ range L, unitBit a (y+((i:ℤ)-↑(L/2))*q)

lemma scaled (cp : a.Coprime q) (L : ℕ) (y : ℤ) :
    samples a q L (y*q) = word a L y := by
  unfold samples word
  apply sum_congr rfl
  intro i _
  rw [← add_mul,scaled_unit cp]
  congr 1
  ring

lemma samples_congr (h : y ≡ z [ZMOD (a:ℤ)]) (q L : ℕ) :
    samples a q L y = samples a q L z := by
  unfold samples
  apply sum_congr rfl
  intro i _
  exact congr_unit (h.add_right _)

lemma full_block (big : 0<a) (b : ℤ) (c : Bit)
    (agree : ∀ z, b ≤ z → z < b+a → samples a q L z = samples a q M z + c) :
    ∀ x, samples a q L x = samples a q M x + c := by
  intro x
  have ne : (a:ℤ) ≠ 0 := by omega
  have l := Int.emod_nonneg (x-b) ne
  have h := Int.emod_lt (x-b) ne
  have e : (x-b)%(a:ℤ) ≡ x-b [ZMOD (a:ℤ)] := by
    unfold Int.ModEq
    rw [Int.emod_emod]
  have e' := e.add_right b
  rw [sub_add_cancel] at e'
  rw [← samples_congr e', ← samples_congr e']
  apply agree <;> omega

lemma centered_zero (big : 2<a) : word a a (↑(a/2)) = 0 := by
  simp only [word,sub_self,zero_add]
  let g (i : ℕ) := if i=0 then 0 else a-i
  apply sum_involution (fun i _ => g i)
  · intro i hi
    have eq : unitBit a (↑(g i)) = unitBit a (↑i) := by
      by_cases h : i=0
      · simp [g,h]
      have lt := mem_range.mp hi
      have e : (↑(g i):ℤ) ≡ -(i:ℤ) [ZMOD (a:ℤ)] := by
        rw [Int.modEq_iff_dvd]
        unfold g
        rw [if_neg h, Nat.cast_sub lt.le,show -(i:ℤ)-((a:ℤ)-i)=-(a:ℤ) by ring]
        exact dvd_neg.mpr (dvd_refl _)
      rw [congr_unit e]
      simp [unitBit]
    rw [eq]
    exact (by decide : ∀ v : Bit, v+v=0) _
  · intro i hi nz fixed
    apply nz
    have bad : ¬ a.Coprime i := by
      by_cases h : i=0
      · simp [h];omega
      have lt := mem_range.mp hi
      unfold g at fixed
      rw [if_neg h] at fixed
      have dv : i ∣ a := ⟨2,by omega⟩
      intro cp
      have := (Nat.coprime_self _).mp (cp.of_dvd_left dv)
      omega
    rw [unitBit,Int.natAbs_natCast,if_neg bad]
  · intro i hi
    rw [mem_range] at hi ⊢
    unfold g
    split <;> omega
  · intro i hi
    rw [mem_range] at hi
    unfold g
    split_ifs <;> omega

lemma all_zero (big : 2<a) (y : ℤ) : word a a y = 0 := by
  have fixed (z : ℤ) : word a a (z+1) = word a a z := by
    rw [← sub_eq_zero, diff,edge,sub_eq_zero]
    apply congr_unit
    symm
    rw [Int.modEq_iff_dvd,add_sub_cancel_left]
  suffices h : ∀ t : ℤ, word a a (↑(a/2)+t) = 0 by
    simpa using h (y-↑(a/2))
  intro t
  induction t using Int.induction_on with
  | zero => simpa using centered_zero big
  | succ i ih => rw [← add_assoc,fixed,ih]
  | pred i ih => rw [← fixed,add_assoc,sub_add_cancel,ih]

lemma samples_zero (big : 2<a) (cp : a.Coprime q) (y : ℤ) : samples a q a y = 0 := by
  obtain ⟨v,w,e⟩ := cp.isCoprime
  have h : y ≡ y*w*(q:ℤ) [ZMOD (a:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(y*v),?_⟩
    calc
      _ = y*w*q-y*(v*a+w*q) := by rw [e,mul_one]
      _ = _ := by ring
  rw [samples_congr h,scaled cp,all_zero big]

/-- Exact classification on any block of a consecutive positions. -/
theorem block_iff (ha : Squarefree a) (big : 2<a) (cp : a.Coprime q)
    (le : L≤a) (me : M≤a) (b : ℤ) (c : Bit) :
    (∀ z, b ≤ z → z < b+a → samples a q L z = samples a q M z + c) ↔
    c=0 ∧ (L=M ∨ (L=0 ∧ M=a) ∨ (M=0 ∧ L=a)) := by
  constructor
  · intro h
    have he := full_block (by omega) b c h
    have eq (y : ℤ) : word a L y = word a M y + c := by
      simpa only [scaled cp] using he (y*q)
    have choices : L=M ∨ (L=0 ∧ M=a) ∨ (M=0 ∧ L=a) := by
      rcases lt_trichotomy L M with lt|e|gt
      · exact Or.inr (Or.inl (ordered ha big lt me c eq))
      · exact Or.inl e
      · exact Or.inr (Or.inr (ordered ha big gt le (-c)
          (fun y => by rw [eq y,add_neg_cancel_right])))
    refine ⟨?_,choices⟩
    have h0 := he 0
    rcases choices with e|⟨e,d⟩|⟨e,d⟩
    · rw [e] at h0
      exact add_left_cancel (h0.symm.trans (add_zero _).symm)
    · rw [e,d,samples_zero big cp,zero_add] at h0
      simpa [samples] using h0.symm
    · rw [e,d,samples_zero big cp] at h0
      simpa [samples] using h0.symm
  · rintro ⟨rfl,eq|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ z _ _
    · rw [eq,add_zero]
    · rw [samples_zero big cp]; simp [samples]
    · rw [samples_zero big cp]; simp [samples]

#print axioms all_zero
#print axioms block_iff
end FirstPrimes.PeriodicFilter
