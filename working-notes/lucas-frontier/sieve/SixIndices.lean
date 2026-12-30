import SampleCoverage

/-! Conditional reduction using the six separate arithmetic drafts.
Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted. -/
namespace FirstPrimes.IndexReduction
open FirstPrimes.Lucas
variable {P C : ℤ}

def extra22 : List ℕ :=
  [44,45,49,50,52,54,63,75,81,90,98,121,125,147,
   150,169,242,289,338,361,529,841]

theorem size22 : extra22.length = 22 ∧ extra22.Nodup := by decide

theorem lift28 (h : Admissible P C) (g : Good 28) (a b : ℕ) :
    Witness P C (2^(a+2)*7^(b+1)) := by
  have eq : 2^(a+2)*7^(b+1) = (2^a*7^b)*28 := by ring
  rw [eq]
  apply (samples_iff (by decide : 1 < 28)).mp (samples_of_good h g) _ (by positivity)
  intro p hp hd
  rcases hp.dvd_mul.mp hd with e|e
  · exact (hp.dvd_of_dvd_pow e).trans (by decide : 2 ∣ 28)
  exact (hp.dvd_of_dvd_pow e).trans (by decide : 7 ∣ 28)

theorem remaining22 (h : Admissible P C) (g28 : Good 28) (g32 : Good 32)
    (g36 : Good 36) (g40 : Good 40) (g48 : Good 48) (g60 : Good 60) :
    (∀ n, 30 < n → Witness P C n) ↔
    (∀ n, 30 < n → NoRepeat n → AllSamples P C n) ∧
    (∀ n ∈ extra22, AllSamples P C n) := by
  rw [remaining23 h g32 g36 g40 g48 g60]
  have sub : ∀ i ∈ extra22, i ∈ remaining := by decide
  have cover : ∀ i ∈ remaining, i = 56 ∨ i ∈ extra22 := by decide
  constructor
  · exact fun ⟨s,r⟩ => ⟨s,fun n hn => r _ (sub n hn)⟩
  rintro ⟨s,r⟩
  refine ⟨s,?_⟩
  intro n hn
  rcases cover n hn with rfl|mem
  · exact multiply_repeat (by decide : Nat.Prime 2) (by decide : 1 < 28)
      (by decide) (samples_of_good h g28)
  exact r _ mem

#print axioms size22
#print axioms lift28
#print axioms remaining22
end FirstPrimes.IndexReduction
