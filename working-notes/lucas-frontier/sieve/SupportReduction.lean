import IndexReduction
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! Sampling from one fixed Lucas recurrence. The coefficients below use
the convention C = -Q. No tail theorem is assumed of the original family. -/
namespace FirstPrimes.IndexReduction
open FirstPrimes.Lucas

def Witness (P C : ℤ) (n : ℕ) : Prop := ∃ l, OddAt P C l n

def Tail (P C : ℤ) : Prop := ∃ B : ℕ, ∀ n, B < n → Witness P C n

/-- Fixing L permits arbitrary exponents of all primes dividing L. -/
def FixedSupports (P C : ℤ) : Prop :=
  ∀ L : ℕ, 0 < L → ∃ B : ℕ, ∀ n, B < n → Supported n L → Witness P C n

def SampleWitness (P C : ℤ) (r i : ℕ) : Prop :=
  Witness (V P C r) (-(-C)^r) i

def BadSupports (P C : ℤ) : Set ℕ :=
  {i | 1 < i ∧ NoRepeat i ∧
    ∃ r, 0 < r ∧ Supported r i ∧ ¬ SampleWitness P C r i}

/-- Remove one repeated prime at a time, retaining all prime divisors.
The index i is squarefree and has precisely the support of n. -/
theorem split_index (n : ℕ) (hn : 1 < n) :
    ∃ r i, 0 < r ∧ 1 < i ∧ NoRepeat i ∧ Supported r i ∧ n = r*i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : NoRepeat n
    · refine ⟨1,n,by decide,hn,h,?_,(one_mul n).symm⟩
      intro p hp hd
      exact (hp.not_dvd_one hd).elim
    unfold NoRepeat at h
    push_neg at h
    obtain ⟨p,hp,k,hk⟩ := h
    rw [mul_assoc] at hk
    have hpos : 0 < k := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he,mul_zero,mul_zero] at hk
      omega
    have hpk : 1 < p*k := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hpos)
    have hlt : p*k < n := by
      rw [hk]
      exact lt_mul_of_one_lt_left (by omega) hp.one_lt
    obtain ⟨r,i,hr,hi,hfree,hs,he⟩ := ih _ hlt hpk
    refine ⟨p*r,i,Nat.mul_pos hp.pos hr,hi,hfree,?_,?_⟩
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with hq'|hq'
      · have hmul : q ∣ r*i := he ▸ dvd_mul_of_dvd_left hq' k
        exact (hq.dvd_mul.mp hmul).elim (hs q hq) id
      exact hs q hq hq'
    rw [hk,he,mul_assoc]

variable {P C : ℤ} {r i : ℕ}

theorem witness_iff (hr : 0 < r) (hi : 1 < i) (hs : Supported r i) :
    Witness P C (r*i) ↔ SampleWitness P C r i :=
  exists_congr fun _ => odd_sample_iff hr hi hs

/-- The exact cutoff version tracks r*i, not just the squarefree support. -/
theorem cutoff_iff {B : ℕ} (hb : 1 ≤ B) :
    (∀ n, B < n → Witness P C n) ↔
    (∀ r i, 0 < r → 1 < i → NoRepeat i → Supported r i → B < r*i →
      SampleWitness P C r i) := by
  constructor
  · intro h r i hr hi _ hs hn
    exact (witness_iff hr hi hs).mp (h _ hn)
  intro h n hn
  obtain ⟨r,i,hr,hi,hf,hs,rfl⟩ := split_index n (hb.trans_lt hn)
  exact (witness_iff hr hi hs).mpr (h _ _ hr hi hf hs hn)

/-- No assumptions on P,C are needed for this structural equivalence. -/
theorem tail_iff :
    Tail P C ↔ FixedSupports P C ∧ (BadSupports P C).Finite := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨fun _ _ => ⟨B, fun n hn _ => hB n hn⟩, (Set.finite_Iic B).subset ?_⟩
    rintro i ⟨hi,_,r,hr,hs,hbad⟩
    apply Set.mem_Iic.mpr
    by_contra! h
    exact hbad ((witness_iff hr hi hs).mp (hB _ (h.trans_le (Nat.le_mul_of_pos_left i hr))))
  rintro ⟨fixed,finite⟩
  let M := finite.toFinset.sup id
  obtain ⟨B,hB⟩ := fixed M.factorial (Nat.factorial_pos M)
  refine ⟨max 1 B, ?_⟩
  intro n hn
  obtain ⟨r,i,hr,hi,hf,hs,rfl⟩ := split_index n ((le_max_left _ _).trans_lt hn)
  by_contra hbad
  have hmem : i ∈ BadSupports P C :=
    ⟨hi,hf,r,hr,hs,fun hw => hbad ((witness_iff hr hi hs).mpr hw)⟩
  have hle : i ≤ M := Finset.le_sup (f := id) (finite.mem_toFinset.mpr hmem)
  apply hbad
  apply hB _ ((le_max_right _ _).trans_lt hn)
  intro p hp hd
  have hpi : p ∣ i := (hp.dvd_mul.mp hd).elim (hs p hp) id
  exact hpi.trans (Nat.dvd_factorial (by omega) hle)

/-- Explicit conditional form for a fixed sequence. -/
theorem tail_iff_finite (fixed : FixedSupports P C) :
    Tail P C ↔ (BadSupports P C).Finite :=
  ⟨fun h => (tail_iff.mp h).2, fun h => tail_iff.mpr ⟨fixed,h⟩⟩

end FirstPrimes.IndexReduction
