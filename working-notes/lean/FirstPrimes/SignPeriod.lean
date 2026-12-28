import FirstPrimes.PathTen

/-! Equations (10) and (11) on the two paths, using only the arithmetic
conditions on the endpoint and level and the indicated sign tests. -/
namespace FirstPrimes.SignPeriod
open FirstPrimes.TransferBits FirstPrimes.ColumnPath FirstPrimes.BuildPath FirstPrimes.PeriodBridge
open FirstPrimes.ResidueMoves FirstPrimes.FloorBoundary FirstPrimes.UnitOrbit
open FirstPrimes.ExceptionalOrbit FirstPrimes.PathTen

variable {k : ℕ} {ps : List ℕ} {a : Col}

theorem regular (a : Col) (bs : List Col) (r : Chain k a bs) :
    Regular a bs ∧ Regular (half a) (bs.map half) := by
  induction bs generalizing a with
  | nil => exact ⟨trivial,trivial⟩
  | cons b bs ih =>
    obtain ⟨e,p,h,t⟩ := r
    obtain ⟨x,y⟩ := ih b t
    have pos : 0 < (half b).2 := by unfold half;split <;> dsimp <;> omega
    exact ⟨⟨e,h,x⟩,half_det a b e p,pos,y⟩

theorem both (dv : (k:ℤ) ∣ a.2) (pre : List Col) (r : Chain k start (pre ++ [a])) :
    Ten k a pre ∧ Ten k (half a) (pre.map half) := by
  obtain ⟨h,g⟩ := regular _ _ r
  rw [List.map_append,List.map_singleton,show half start = start by decide] at g
  refine ⟨ten _ _ _ h dv,ten _ _ _ g ?_⟩
  unfold half
  split
  · exact dvd_mul_of_dvd_right dv _
  · exact dv

theorem adjoined {d q : ℕ} [Fact q.Prime] (l : Level k ps)
    (up : Level (3*k) (3::ps)) (no : ¬ 3 ∣ k) (full : Full k ps) (cover : Covers (3*k) (3::ps))
    (eq : k = d*q) (co : d.Coprime q) (big : 1 < d) (hq : 7 ≤ q)
    (sign : Invariant k ∨ Twist k d q)
    (ha : 0 < a.2) (odd : Odd a.1) (cop : a.1.natAbs.Coprime a.2.toNat) (dv : (↑(3*k:ℕ):ℤ) ∣ a.2) :
    ∃ z : ℤ, period (3*k) (3::ps) a = 16*(z:ℚ) :=
  Eleven.adjoined l up no full cover eq co big hq sign ha odd cop dv (both dv)

theorem paired (l : Level k ps) (up : Level (3*k) ps) (div : 3 ∣ k)
    (cover : Covers (3*k) ps) (full : Full (3*k) ps) (sign : Invariant (3*k))
    (ha : 0 < a.2) (odd : Odd a.1) (cop : a.1.natAbs.Coprime a.2.toNat)
    (dv : (↑(3*k:ℕ):ℤ) ∣ a.2) :
    ∃ z : ℤ, period (3*k) ps a - period k ps a = 16*(z:ℚ) :=
  Eleven.paired l up div cover full sign ha odd cop dv (both dv)

end FirstPrimes.SignPeriod
