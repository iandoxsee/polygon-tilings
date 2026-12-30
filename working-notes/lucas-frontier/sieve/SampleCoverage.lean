import SampleBoundary

/-! The coefficient convention is C = -Q. No arithmetic input is hidden
inside the support tests. -/
namespace FirstPrimes.IndexReduction
open FirstPrimes.Lucas
variable {P C : ℤ}

def eight : List ℕ := [5,7,11,13,17,19,23,29]

private theorem cover : ∀ i ∈ extra, 30 < i ∧ ∃ q ∈ eight, i ∣ (6*q)^5 := by decide

/-- For a single sequence, it suffices to know the squarefree
sampled theorem above 30 and cover the eight supports in "eight".
The second condition puts no limit on the exponents. -/
theorem eight_iff :
    (∀ n, 30 < n → Witness P C n) ↔
    (∀ i, 30 < i → NoRepeat i → AllSamples P C i) ∧
    (∀ q ∈ eight, ∀ n, 30 < n → Supported n (6*q) → Witness P C n) := by
  constructor
  · intro h
    exact ⟨(sampled_sharp_iff.mp h).1,fun _ _ n hn _ => h n hn⟩
  rintro ⟨sf,eightOk⟩
  apply sampled_sharp_iff.mpr
  refine ⟨sf,?_⟩
  intro i hi
  obtain ⟨big,q,hq,div⟩ := cover i hi
  apply (samples_iff (by omega : 1 < i)).mpr
  intro r hr hs
  apply eightOk q hq _ (big.trans_le (Nat.le_mul_of_pos_left i hr))
  intro p hp hd
  have aux := (hp.dvd_mul.mp hd).elim (hs p hp) id
  exact hp.dvd_of_dvd_pow (aux.trans div)

def remaining : List ℕ :=
  [44,45,49,50,52,54,56,63,75,81,90,98,121,125,147,
   150,169,242,289,338,361,529,841]

theorem size : remaining.length = 23 ∧ remaining.Nodup := by decide

/-- Conditional on five universal indices. -/
theorem remaining23 (h : Admissible P C) (g32 : Good 32) (g36 : Good 36)
    (g40 : Good 40) (g48 : Good 48) (g60 : Good 60) :
    (∀ n, 30 < n → Witness P C n) ↔
    (∀ n, 30 < n → NoRepeat n → AllSamples P C n) ∧
    (∀ n ∈ remaining, AllSamples P C n) := by
  rw [sampled_sharp_iff]
  constructor
  · have sub : ∀ i ∈ remaining, i ∈ extra := by decide
    exact fun ⟨s,r⟩ => ⟨s,fun n hn => r _ (sub n hn)⟩
  rintro ⟨s,r⟩
  refine ⟨s,?_⟩
  intro n hn
  have c : ∀ i ∈ extra, i = 32 ∨ i = 36 ∨ i = 48 ∨ i = 40 ∨ i = 60 ∨ i ∈ remaining := by decide
  rcases c n hn with rfl|rfl|rfl|rfl|rfl|mem
  · exact samples_of_good h g32
  · exact samples_of_good h g36
  · exact samples_of_good h g48
  · exact samples_of_good h g40
  · exact samples_of_good h g60
  exact r _ mem

theorem lift32 (h : Admissible P C) (g : Good 32) (a : ℕ) :
    Witness P C (2^(a+5)) := by
  rw [pow_add]
  apply (samples_iff (by decide : 1 < 32)).mp (samples_of_good h g) _ (by positivity)
  exact fun p hp hd => (hp.dvd_of_dvd_pow hd).trans (by decide : 2 ∣ 32)

theorem lift48 (h : Admissible P C) (g : Good 48) (a b : ℕ) :
    Witness P C (2^(a+4)*3^(b+1)) := by
  have eq : 2^(a+4)*3^(b+1) = (2^a*3^b)*48 := by ring
  rw [eq]
  apply (samples_iff (by decide : 1 < 48)).mp (samples_of_good h g) _ (by positivity)
  intro p hp hd
  rcases hp.dvd_mul.mp hd with e|e
  · exact (hp.dvd_of_dvd_pow e).trans (by decide : 2 ∣ 48)
  exact (hp.dvd_of_dvd_pow e).trans (by decide : 3 ∣ 48)

theorem lift40 (h : Admissible P C) (g : Good 40) (a b : ℕ) :
    Witness P C (2^(a+3)*5^(b+1)) := by
  have eq : 2^(a+3)*5^(b+1) = (2^a*5^b)*40 := by ring
  rw [eq]
  apply (samples_iff (by decide : 1 < 40)).mp (samples_of_good h g) _ (by positivity)
  intro p hp hd
  rcases hp.dvd_mul.mp hd with e|e
  · exact (hp.dvd_of_dvd_pow e).trans (by decide : 2 ∣ 40)
  exact (hp.dvd_of_dvd_pow e).trans (by decide : 5 ∣ 40)
theorem lift60 (h : Admissible P C) (g : Good 60) (a b c : ℕ) :
    Witness P C (2^(a+2)*3^(b+1)*5^(c+1)) := by
  have eq : 2^(a+2)*3^(b+1)*5^(c+1) = (2^a*3^b*5^c)*60 := by ring
  rw [eq]
  apply (samples_iff (by decide : 1 < 60)).mp (samples_of_good h g) _ (by positivity)
  intro p hp hd
  rcases hp.dvd_mul.mp hd with e|e
  · rcases hp.dvd_mul.mp e with d|d
    · exact (hp.dvd_of_dvd_pow d).trans (by decide : 2 ∣ 60)
    exact (hp.dvd_of_dvd_pow d).trans (by decide : 3 ∣ 60)
  exact (hp.dvd_of_dvd_pow e).trans (by decide : 5 ∣ 60)

#print axioms eight_iff
#print axioms remaining23
#print axioms lift32
#print axioms lift40
#print axioms lift48
#print axioms lift60
end FirstPrimes.IndexReduction
