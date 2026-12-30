import SupportReduction

/-! Preserve the original sequence, even when the sampled coefficients
leave its family. As in SupportReduction, C = -Q. -/
namespace FirstPrimes.IndexReduction
open FirstPrimes.Lucas

/-- All samples whose strides have prime factors among those of i. -/
def AllSamples (P C : ℤ) (i : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → Supported r i → SampleWitness P C r i

variable {P C : ℤ}

theorem samples_iff {i : ℕ} (hi : 1 < i) :
    AllSamples P C i ↔ ∀ r : ℕ, 0 < r → Supported r i → Witness P C (r*i) := by
  constructor
  · exact fun h r hr hs => (witness_iff hr hi hs).mpr (h r hr hs)
  exact fun h r hr hs => (witness_iff hr hi hs).mp (h r hr hs)

theorem multiply_repeat {p i : ℕ} (hp : p.Prime) (hi : 1 < i) (hd : p ∣ i)
    (h : AllSamples P C i) : AllSamples P C (p*i) := by
  have large := hi.trans_le (Nat.le_mul_of_pos_left i hp.pos)
  apply (samples_iff large).mpr
  intro r hr hs
  rw [← mul_assoc]
  apply (samples_iff hi).mp h _ (Nat.mul_pos hr hp.pos)
  intro q hq hdiv
  rcases hq.dvd_mul.mp hdiv with e|e
  · exact (hq.dvd_mul.mp (hs q hq e)).elim (fun d => d.trans hd) id
  exact e.trans hd

theorem sampled_boundary_iff {B : ℕ} (hb : 1 ≤ B) :
    (∀ n, B < n → Witness P C n) ↔ ∀ i, Boundary B i → AllSamples P C i := by
  constructor
  · intro h i hB
    apply (samples_iff (hb.trans_lt hB.1)).mpr
    exact fun r hr _ => h _ (hB.1.trans_le (Nat.le_mul_of_pos_left i hr))
  intro h n hn
  suffices aux : ∀ i, B < i → AllSamples P C i by
    rw [← one_mul n]
    apply (samples_iff (hb.trans_lt hn)).mp (aux n hn) 1 (by decide)
    exact fun p hp hd => (hp.not_dvd_one hd).elim
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hmin : ∀ p : ℕ, p.Prime → p*p ∣ i → i ≤ B*p
    · exact h i ⟨hi,hmin⟩
    push_neg at hmin
    obtain ⟨p,hp,⟨m,hm⟩,hlarge⟩ := hmin
    rw [mul_assoc] at hm
    rw [hm,mul_comm B] at hlarge
    have big := lt_of_mul_lt_mul_left' hlarge
    have small : p*m < i := hm.symm ▸ lt_mul_of_one_lt_left (Nat.zero_lt_of_lt big) hp.one_lt
    rw [hm]
    exact multiply_repeat hp (hb.trans_lt big) (dvd_mul_right p m) (ih _ small big)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem sampledTable :
    ∀ p ∈ List.range 31, p.Prime → ∀ s ∈ List.range 31, p ∣ s → 30 < p*s →
    (4 ∣ p*s → p*s ≤ 60) → (9 ∣ p*s → p*s ≤ 90) → p*s ∈ extra := by
  decide
theorem sampled_sharp_iff :
    (∀ n, 30 < n → Witness P C n) ↔
    (∀ n, 30 < n → NoRepeat n → AllSamples P C n) ∧ (∀ n ∈ extra, AllSamples P C n) := by
  constructor
  · intro h
    have above : ∀ n ∈ extra, 30 < n := by decide
    have all : ∀ n, 30 < n → AllSamples P C n := by
      intro n hn
      apply (samples_iff (show 1 < n by omega)).mpr
      exact fun r hr _ => h _ (hn.trans_le (Nat.le_mul_of_pos_left n hr))
    exact ⟨fun n hn _ => all n hn, fun n mem => all n (above n mem)⟩
  rintro ⟨sf,rest⟩
  apply (sampled_boundary_iff (by decide : 1 ≤ 30)).mpr
  rintro n ⟨hn,minimal⟩
  by_cases h : NoRepeat n
  · exact sf n hn h
  unfold NoRepeat at h
  push_neg at h
  obtain ⟨p,hp,hdiv⟩ := h
  have bd := minimal p hp hdiv
  obtain ⟨m,hm⟩ := hdiv
  rw [mul_assoc] at hm
  subst n
  have hs : p*m ≤ 30 := by
    rw [mul_comm 30] at bd
    exact Nat.le_of_mul_le_mul_left bd hp.pos
  have hps : 0 < p*m := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hn; omega)
  have small := Nat.le_of_dvd hps (dvd_mul_right p m)
  apply rest
  exact sampledTable p (List.mem_range.mpr (by omega)) hp _ (List.mem_range.mpr (by omega))
    (dvd_mul_right p m) hn (minimal 2 Nat.prime_two) (minimal 3 Nat.prime_three)

theorem samples_of_good {i : ℕ} (h : Admissible P C) (good : Good i) :
    AllSamples P C i :=
  fun _ hr _ => good _ _ (sample h hr)

theorem lift36 (h : Admissible P C) (g : Good 36) (a b : ℕ) :
    Witness P C (2^(a+2)*3^(b+2)) := by
  have eq : 2^(a+2)*3^(b+2) = (2^a*3^b)*36 := by ring
  rw [eq]
  apply (samples_iff (by decide : 1 < 36)).mp (samples_of_good h g) _ (by positivity)
  intro p hp hd
  rcases hp.dvd_mul.mp hd with e|e
  · exact (hp.dvd_of_dvd_pow e).trans (by decide : 2 ∣ 36)
  exact (hp.dvd_of_dvd_pow e).trans (by decide : 3 ∣ 36)

theorem remaining27 (h : Admissible P C) (g : Good 36) :
    (∀ n, 30 < n → Witness P C n) ↔
    (∀ n, 30 < n → NoRepeat n → AllSamples P C n) ∧
    (∀ n ∈ extra, n ≠ 36 → AllSamples P C n) := by
  rw [sampled_sharp_iff]
  constructor
  · exact fun ⟨f,r⟩ => ⟨f, fun n mem _ => r n mem⟩
  refine fun ⟨f,r⟩ => ⟨f,?_⟩
  intro n mem
  by_cases e : n = 36
  · subst n
    exact samples_of_good h g
  exact r n mem e

#print axioms sampled_sharp_iff
#print axioms lift36
#print axioms remaining27
end FirstPrimes.IndexReduction
