import FirstPrimes.QuarterObstruction

/-! The three short lists in comparable.md, with signed representatives.
A multiplier 1-d acts modulo d*e. For the odd list the modulus doubles
since both sides are odd. We express "hit" using a signed target. -/
namespace SingleOverlap
variable {d e R x y : ℤ}

def Hit (d e R x : ℤ) : Prop :=
  0 < x ∧ x < R ∧ ¬ e ∣ x ∧
    ∃ y : ℤ, -R < y ∧ y < R ∧ d*e ∣ (1-d)*x - y

private theorem short (he : 0 < e) (hd : e ∣ y) (lo : -e < y) (hi : y < e) :
    y = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)

theorem criterion (hR : R ≤ d) :
    Hit d e R x ↔ 0 < x ∧ x < R ∧ ¬ e ∣ x ∧ d - R < x ∧ e ∣ x-1 := by
  constructor
  · rintro ⟨hx,hx',unit,y,hy,hy',hit⟩
    have hd : d ≠ 0 := by omega
    have diff : d ∣ x-y := by
      have a : d ∣ (1-d)*x-y := dvd_trans (dvd_mul_right d e) hit
      convert dvd_add a (dvd_mul_right d x) using 1
      ring
    have sy : y = x ∨ y = x-d := by
      by_cases le : x-y < d
      · have := short (by omega) diff (by omega) le
        omega
      have := short (by omega) (dvd_sub diff (dvd_refl d)) (by omega) (by omega)
      omega
    rcases sy with rfl|rfl
    · rw [show (1-d)*y-y = -(d*y) by ring, dvd_neg] at hit
      exact (unit (Int.dvd_of_mul_dvd_mul_left hd hit)).elim
    · rw [show (1-d)*x-(x-d) = -(d*(x-1)) by ring, dvd_neg] at hit
      exact ⟨hx,hx',unit,by omega,Int.dvd_of_mul_dvd_mul_left hd hit⟩
  · rintro ⟨hx,hx',unit,lo,h⟩
    refine ⟨hx,hx',unit,x-d,by omega,by omega,?_⟩
    rw [show (1-d)*x-(x-d) = -(d*(x-1)) by ring, dvd_neg]
    exact mul_dvd_mul_left d h

theorem narrow (hd : 1 < d) (he : d < e) :
    Hit d e d x ↔ x = 1 := by
  rw [criterion (le_refl _)]
  constructor
  · rintro ⟨hx,hx',_,_,div⟩
    have := short (by omega) div (by omega) (by omega)
    omega
  · rintro rfl
    refine ⟨by omega,hd,?_,by omega,by simp⟩
    exact fun h => absurd (short (by omega) h (by omega) (by omega)) (by decide)

theorem wide (he : 1 < e) (lo : 2*e+1 < d) (hi : d < 3*e) :
    Hit d e (2*e) x ↔ x = e+1 := by
  rw [criterion (by omega)]
  constructor
  · rintro ⟨hx,hx',_,bound,div⟩
    have := short (by omega) (dvd_sub div (dvd_refl e)) (by omega) (by omega)
    omega
  · rintro rfl
    refine ⟨by omega,by omega,?_,by omega,by simp⟩
    intro div
    have a : e ∣ (1:ℤ) := by simpa using dvd_sub div (dvd_refl e)
    have := short (by omega) a (by omega) (by omega)
    omega

#print axioms narrow
#print axioms wide
end SingleOverlap
