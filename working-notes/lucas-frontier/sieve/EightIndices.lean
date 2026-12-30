import SixIndices

/-! Conditional index reduction after 44 and 52. The eight underlying
arithmetic assertions appear as hypotheses. As elsewhere C = -Q.
Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted. -/
namespace FirstPrimes.IndexReduction
open FirstPrimes.Lucas
variable {P C : ℤ}

def extra20 : List ℕ :=
  [45,49,50,54,63,75,81,90,98,121,125,147,150,169,242,289,338,361,529,841]

theorem size20 : extra20.length = 20 ∧ extra20.Nodup ∧
    (∀ i ∈ extra20, 30 < i) := by decide

theorem lift_four (h : Admissible P C) (p : ℕ) (hp : 0 < p)
    (g : Good (4*p)) (a b : ℕ) : Witness P C (2^(a+2)*p^(b+1)) := by
  have eq : 2^(a+2)*p^(b+1) = (2^a*p^b)*(4*p) := by ring
  rw [eq]
  apply (samples_iff (by omega : 1 < 4*p)).mp (samples_of_good h g) _ (by positivity)
  intro r hr hd
  rcases hr.dvd_mul.mp hd with e|e
  · exact (hr.dvd_of_dvd_pow e).trans (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) p)
  exact (hr.dvd_of_dvd_pow e).trans (dvd_mul_left p 4)

theorem lift44 (h : Admissible P C) (g : Good 44) (a b : ℕ) :
    Witness P C (2^(a+2)*11^(b+1)) := lift_four h 11 (by decide) g a b

theorem lift52 (h : Admissible P C) (g : Good 52) (a b : ℕ) :
    Witness P C (2^(a+2)*13^(b+1)) := lift_four h 13 (by decide) g a b

/-- A fixed sequence requires the squarefree and extra tests on all
positive strides supported on the corresponding index. -/
theorem remaining20 (h : Admissible P C) (g28 : Good 28) (g32 : Good 32)
    (g36 : Good 36) (g40 : Good 40) (g44 : Good 44) (g48 : Good 48)
    (g52 : Good 52) (g60 : Good 60) :
    (∀ n, 30 < n → Witness P C n) ↔
    (∀ n, 30 < n → NoRepeat n → AllSamples P C n) ∧
    (∀ n ∈ extra20, AllSamples P C n) := by
  rw [remaining22 h g28 g32 g36 g40 g48 g60]
  have sub : ∀ i ∈ extra20, i ∈ extra22 := by decide
  have cover : ∀ i ∈ extra22, i = 44 ∨ i = 52 ∨ i ∈ extra20 := by decide
  constructor
  · exact fun ⟨s,r⟩ => ⟨s,fun n hn => r _ (sub n hn)⟩
  rintro ⟨s,r⟩
  refine ⟨s,?_⟩
  intro n hn
  rcases cover n hn with rfl|rfl|mem
  · exact samples_of_good h g44
  · exact samples_of_good h g52
  exact r _ mem

/-- In the universal problem every admissible sample is already among
the quantified coefficient pairs, so the residual goals can use Good. -/
theorem universal20 (g28 : Good 28) (g32 : Good 32)
    (g36 : Good 36) (g40 : Good 40) (g44 : Good 44) (g48 : Good 48)
    (g52 : Good 52) (g60 : Good 60) :
    (∀ n, 30 < n → Good n) ↔
    (∀ n, 30 < n → NoRepeat n → Good n) ∧
    (∀ n ∈ extra20, Good n) := by
  constructor
  · exact fun h => ⟨fun n hn _ => h n hn, fun n hn => h n (size20.2.2 n hn)⟩
  rintro ⟨sf,rest⟩ n hn P C h
  apply (remaining20 h g28 g32 g36 g40 g44 g48 g52 g60).mpr _ n hn
  exact ⟨fun m hm sq => samples_of_good h (sf m hm sq),
    fun m hm => samples_of_good h (rest m hm)⟩

/-- Explicit witness conclusion for the minus-Q convention. -/
theorem target20 (g28 : Good 28) (g32 : Good 32)
    (g36 : Good 36) (g40 : Good 40) (g44 : Good 44) (g48 : Good 48)
    (g52 : Good 52) (g60 : Good 60)
    (sf : ∀ n, 30 < n → NoRepeat n → Good n)
    (rest : ∀ n ∈ extra20, Good n)
    (P Q : ℤ) (h : Admissible P (-Q)) (n : ℕ) (hn : 30 < n) :
    ∃ l : ℕ, l.Prime ∧ ¬ (l:ℤ) ∣ P^2-4*Q ∧ (l:ℤ) ∣ U P (-Q) n ∧
      (∀ i : ℕ, 0 < i → i < n → ¬ (l:ℤ) ∣ U P (-Q) i) ∧
      ∃ k : ℕ, (l:ℤ)^(2*k+1) ∣ U P (-Q) n ∧ ¬ (l:ℤ)^(2*k+2) ∣ U P (-Q) n := by
  obtain ⟨l,⟨pr,dis,dvd,first⟩,odd⟩ :=
    (universal20 g28 g32 g36 g40 g44 g48 g52 g60).mpr ⟨sf,rest⟩ n hn P (-Q) h
  rw [show P^2-4*Q = P^2+4*(-Q) by ring]
  exact ⟨l,pr,dis,dvd,first,odd⟩

#print axioms size20
#print axioms lift_four
#print axioms lift44
#print axioms lift52
#print axioms remaining20
#print axioms universal20
#print axioms target20
end FirstPrimes.IndexReduction
