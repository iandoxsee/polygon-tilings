import CyclicPowers

/-! Exact arithmetic for instances of the family of bounds.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CyclicPowers
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
theorem factors : factor 1 = 1 ∧ factor 2 = 3 ∧ factor 3 = 18 ∧
    factor 4 = 216 ∧ factor 5 = 3240 := by decide +kernel

/-- n is the least positive integer satisfying the indicated size test. -/
def first (r D n : ℕ) := (n-1)^r < threshold r D ∧ threshold r D ≤ n^r

theorem five : first 1 5 106168320 ∧ first 2 5 6635520 ∧ first 3 5 4180116 := by
  simp only [first,threshold,factors.1,factors.2.1,factors.2.2.1]
  decide +kernel

theorem fifteen :
    first 1 15 81537269760 ∧ first 2 15 1274019840 ∧ first 4 15 450434035 := by
  simp only [first,threshold,factors.1,factors.2.1,factors.2.2.2.1]
  decide +kernel

#print axioms factors
#print axioms five
#print axioms fifteen
end FirstPrimes.CyclicPowers
