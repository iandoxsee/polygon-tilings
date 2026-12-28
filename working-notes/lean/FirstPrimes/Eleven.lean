import FirstPrimes.IntegerPeriod

namespace FirstPrimes.Eleven
open FirstPrimes.TransferBits FirstPrimes.ColumnPath FirstPrimes.BuildPath FirstPrimes.PeriodBridge
open FirstPrimes.ResidueMoves FirstPrimes.FloorBoundary FirstPrimes.UnitOrbit
open FirstPrimes.ExceptionalOrbit FirstPrimes.IntegerPeriod

variable {k : ℕ} {ps : List ℕ} {a : Col}

theorem adjoined {d q : ℕ} [Fact q.Prime] (l : Level k ps)
    (up : Level (3*k) (3::ps)) (no : ¬ 3 ∣ k) (full : Full k ps) (cover : Covers (3*k) (3::ps))
    (eq : k = d*q) (co : d.Coprime q) (big : 1 < d) (hq : 7 ≤ q)
    (sign : Invariant k ∨ Twist k d q)
    (ha : 0 < a.2) (odd : Odd a.1) (cop : a.1.natAbs.Coprime a.2.toNat) (dv : (↑(3*k:ℕ):ℤ) ∣ a.2)
    (ten : ∀ pre : List Col, Chain (3*k) start (pre ++ [a]) →
      Ten (3*k) a pre ∧ Ten (3*k) (half a) (pre.map half)) :
    ∃ z : ℤ, period (3*k) (3::ps) a = 16*(z:ℚ) :=
  conclude up.odd (period_int up ha odd cop dv)
    (PeriodBridge.adjoined l up no full cover eq co big hq sign ha cop dv ten)

theorem paired (l : Level k ps) (up : Level (3*k) ps) (div : 3 ∣ k)
    (cover : Covers (3*k) ps) (full : Full (3*k) ps) (sign : Invariant (3*k))
    (ha : 0 < a.2) (odd : Odd a.1) (cop : a.1.natAbs.Coprime a.2.toNat)
    (dv : (↑(3*k:ℕ):ℤ) ∣ a.2)
    (ten : ∀ pre : List Col, Chain (3*k) start (pre ++ [a]) →
      Ten (3*k) a pre ∧ Ten (3*k) (half a) (pre.map half)) :
    ∃ z : ℤ, period (3*k) ps a - period k ps a = 16*(z:ℚ) := by
  obtain ⟨x,hx⟩ := period_int up ha odd cop dv
  obtain ⟨y,hy⟩ := period_int l ha odd cop
    (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)) dv)
  exact conclude up.odd ⟨x-y,by rw [Int.cast_sub,hx,hy]⟩
    (PeriodBridge.paired l up div cover full sign ha cop dv ten)

end FirstPrimes.Eleven
