import FirstPrimes.WeightPath
namespace FirstPrimes.PeriodBridge
open FirstPrimes.PathEight FirstPrimes.ColumnPath FirstPrimes.TransferBits FirstPrimes.BuildPath
open FirstPrimes.WeightPath FirstPrimes.TripleLift FirstPrimes.FloorBoundary
open FirstPrimes.ResidueMoves FirstPrimes.UnitOrbit FirstPrimes.ExceptionalOrbit

def ded (a : ℤ) (c : ℕ) : ℚ := D c a 1 / c
def endpoint (a : Col) (v : ℕ) : ℚ :=
  v*ded a.1 (a.2.toNat / v) - (v:ℚ)^2*ded a.1 a.2.toNat
def R (k : ℕ) (ps : List ℕ) (a : Col) := -12 * mob k ps (endpoint a)
def period (k : ℕ) (ps : List ℕ) (a : Col) := R k ps a - R k ps (half a)

/-- Equation (10) on the indicated data. The last column is a.
Both the original path and its halved image start at (1,0). -/
def Ten (k : ℕ) (a : Col) (pre : List Col) :=
  ∀ v : ℕ, 0 < v → v ∣ k →
    12*raw v start (pre ++ [a]) = 12*endpoint a v +
      3*v*((v:ℚ)-1)*pre.length + interior start (pre ++ [a]) v

variable {k : ℕ} {ps : List ℕ} {a : Col} {pre : List Col}

theorem nine (l : Level k ps) (h : Ten k a pre) (g : Ten k (half a) (pre.map half)) :
    ∃ z : ℤ, period k ps a + 12*changeY k ps (pre ++ [a]) = 64*(z:ℚ) := by
  have formula {b : Col} {s : List Col} (e : Ten k b s) :
      ∃ z : ℤ, R k ps b + 12*Y k ps start (s ++ [b]) =
        mob k ps (fun v => 3*v*((v:ℚ)-1)*s.length) + 64*(z:ℚ) := by
    obtain ⟨z,hz⟩ := correction64 l start (s ++ [b])
    have u := agree l (f:=fun v => 12*raw v start (s ++ [b]))
      (g:=fun v => 12*endpoint b v + 3*v*((v:ℚ)-1)*s.length + interior start (s ++ [b]) v) e
    rw [times,total,plus,plus,times,hz] at u
    exact ⟨z,by unfold R;linear_combination u⟩
  obtain ⟨x,hx⟩ := formula h
  obtain ⟨y,hy⟩ := formula g
  rw [List.length_map] at hy
  refine ⟨x-y,?_⟩
  rw [period,changeY,List.map_append,List.map_singleton,show half start = start by decide]
  push_cast
  linear_combination hx - hy

theorem adjoined {d q : ℕ} [Fact q.Prime] (l : Level k ps)
    (up : Level (3*k) (3::ps)) (no : ¬ 3 ∣ k) (full : Full k ps) (cover : Covers (3*k) (3::ps))
    (eq : k = d*q) (co : d.Coprime q) (big : 1 < d) (hq : 7 ≤ q)
    (sign : Invariant k ∨ Twist k d q)
    (ha : 0 < a.2) (cop : a.1.natAbs.Coprime a.2.toNat) (dv : (↑(3*k:ℕ):ℤ) ∣ a.2)
    (ten : ∀ pre : List Col, Chain (3*k) start (pre ++ [a]) →
      Ten (3*k) a pre ∧ Ten (3*k) (half a) (pre.map half)) :
    ∃ z : ℤ, (↑(3*k:ℕ):ℚ)*period (3*k) (3::ps) a = 16*(z:ℚ) := by
  obtain ⟨s,r,w,hw⟩ := BuildPath.adjoined l up no full cover eq co big hq sign a ha cop dv
  obtain ⟨h,g⟩ := ten s r
  obtain ⟨x,hx⟩ := nine up h g
  refine ⟨4*(3*k:ℕ)*x-3*w,?_⟩
  push_cast at *
  linear_combination 3*(k:ℚ)*hx - 12*hw

theorem paired (l : Level k ps) (up : Level (3*k) ps) (div : 3 ∣ k)
    (cover : Covers (3*k) ps) (full : Full (3*k) ps) (sign : Invariant (3*k))
    (ha : 0 < a.2) (cop : a.1.natAbs.Coprime a.2.toNat) (dv : (↑(3*k:ℕ):ℤ) ∣ a.2)
    (ten : ∀ pre : List Col, Chain (3*k) start (pre ++ [a]) →
      Ten (3*k) a pre ∧ Ten (3*k) (half a) (pre.map half)) :
    ∃ z : ℤ, (↑(3*k:ℕ):ℚ)*(period (3*k) ps a - period k ps a) = 16*(z:ℚ) := by
  obtain ⟨s,r,w,hw⟩ := BuildPath.paired l up div cover full sign a ha cop dv
  obtain ⟨h,g⟩ := ten s r
  obtain ⟨x,hx⟩ := nine up h g
  obtain ⟨y,hy⟩ := nine l (a:=a) (pre:=s)
    (fun v hv d => h v hv (dvd_mul_of_dvd_right d 3))
    (fun v hv d => g v hv (dvd_mul_of_dvd_right d 3))
  refine ⟨4*(3*k:ℕ)*(x-y)-3*w,?_⟩
  push_cast at *
  linear_combination 3*(k:ℚ)*hx - 3*(k:ℚ)*hy - 12*hw

theorem remove_odd (odd : Odd k) (n : ℤ) (h : ∃ z : ℤ, (k:ℚ)*n = 16*(z:ℚ)) :
    16 ∣ n := by
  obtain ⟨z,hz⟩ := h
  have a : (k:ℤ)*n = 16*z := by exact_mod_cast hz
  have co : Nat.Coprime 16 k := by
    have c := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ k by obtain ⟨u,hu⟩ := odd;omega)
    exact c.pow_left 4
  have d : (↑(16:ℕ):ℤ) ∣ (k:ℤ)*n := ⟨z,a⟩
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at d
  exact Int.natCast_dvd.mpr (co.dvd_of_dvd_mul_left d)

end FirstPrimes.PeriodBridge
