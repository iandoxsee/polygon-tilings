import FirstPrimes.DedekindEval

namespace FirstPrimes.PeriodExamples
open FirstPrimes.DedekindEval FirstPrimes.TransferBits FirstPrimes.ResidueMoves
open FirstPrimes.FloorBoundary FirstPrimes.UnitOrbit FirstPrimes.ExceptionalOrbit
open FirstPrimes.PeriodBridge

set_option maxRecDepth 8000 in
theorem first : test 105 [3,5,7] 211 1680 = 58632 := by decide +kernel

set_option maxRecDepth 8000 in
theorem second : test 45 [3,5] 271 630 - test 15 [3,5] 271 630 = -648 := by decide +kernel

theorem small (k : ℕ) (pos : 0 < k) (o : Odd k) (dvd : 15 ∣ k) : Level k [3,5] := by
  refine ⟨pos,o,dvd,?_,by decide,by decide⟩
  intro p h
  simp at h
  rcases h with rfl|rfl <;> decide

theorem large : Level 105 [3,5,7] := by
  refine ⟨by decide,by decide,by decide,?_,by decide,by decide⟩
  intro p h
  simp at h
  rcases h with rfl|rfl|rfl <;> decide

theorem period105 : period 105 [3,5,7] (211,1680) = 58632 :=
  (test_eq large 211 1680 (by decide) (by decide) (by decide) (by decide)).trans first

theorem period45 : period 45 [3,5] (271,630) - period 15 [3,5] (271,630) = -648 := by
  refine Eq.trans (congrArg₂ (· - ·) (test_eq (small 45 (by decide) (by decide) (by decide)) 271 630 (by decide)
    (by decide) (by decide) (by decide)) (test_eq (small 15 (by decide) (by decide) (by decide))
    271 630 (by decide) (by decide) (by decide) (by decide))) second

theorem excludes45 : ¬ Invariant 45 := by
  intro sign
  have f : Full 45 [3,5] := by
    intro p hp d
    rw [show 45 = 3*(3*5) by decide,hp.dvd_mul,hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)] at d
    simpa using d
  have c : Covers 45 [3,5] := by
    intro p hp d ne
    have mem := f p hp d
    have e : p=5 := by simpa [ne] using mem
    exact ⟨mem,by rw [e];decide⟩
  obtain ⟨z,h⟩ := SignPeriod.paired (a:=(271,630))
    (small 15 (by decide) (by decide) (by decide)) (small 45 (by decide) (by decide) (by decide))
    (by decide) c f sign (by decide) (by decide) (by decide) (by decide)
  change period 45 [3,5] (271,630) - period 15 [3,5] (271,630) = 16*(z:ℚ) at h
  rw [period45] at h
  have he : -648 = 16*z := by exact_mod_cast h
  omega

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem excludes35 : ¬ (Invariant 35 ∨ Twist 35 5 7) := by
  intro sign
  have l : Level 35 [5,7] := by
    refine ⟨by decide,by decide,by decide,?_,by decide,by decide⟩
    intro p h
    simp at h
    rcases h with rfl|rfl <;> decide
  have f : Full 35 [5,7] := by
    intro p hp d
    rw [show 35=5*7 by decide,hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)] at d
    simpa using d
  have c : Covers (3*35) [3,5,7] := by
    intro p hp d ne
    have mem := f p hp ((hp.dvd_mul.mp d).resolve_left
      (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ne))
    simp at mem
    rcases mem with rfl|rfl <;> decide
  obtain ⟨z,h⟩ := SignPeriod.adjoined (a:=(211,1680)) l large (by decide) f c
    (d:=5) (q:=7) (by decide) (by decide) (by decide) (by decide) sign
    (by decide) (by decide) (by decide) (by decide)
  change period 105 [3,5,7] (211,1680) = 16*(z:ℚ) at h
  rw [period105] at h
  have he : 58632 = 16*z := by exact_mod_cast h
  omega

end FirstPrimes.PeriodExamples
