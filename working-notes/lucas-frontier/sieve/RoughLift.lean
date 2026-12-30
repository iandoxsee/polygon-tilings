import Mathlib.Tactic.Ring
namespace FirstPrimes.RoughLift

/-- Even noncoprime entries cannot cause a boundary correction at a large
denominator. kM+ay is a multiple of b and the tie implies b divides dk. -/
theorem noTie (a b M y d k v s : ℤ) (pos : 0 < b)
    (repr : b ∣ k*M+a*y)
    (size : -b < (v*b-s*a)*d*y ∧ (v*b-s*a)*d*y < b)
    (nonzero : (v*b-s*a)*d*y ≠ 0) : ¬ b ∣ d*k := by
  rintro ⟨u,hu⟩
  obtain ⟨w,hw⟩ := repr
  have h : b ∣ (v*b-s*a)*d*y := by
    refine ⟨v*d*y-s*d*w+s*u*M, ?_⟩
    calc
      _ = v*d*y*b - s*d*(k*M+a*y)+s*(d*k)*M := by ring
      _ = _ := by rw [hw,hu];ring
  exact nonzero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega))

/-- Colliding affine offsets at a prime force the determinant to vanish there. -/
theorem unitSlope (a b u v p t : ℤ)
    (h : ¬ p ∣ u*b-v*a) (zero : p ∣ u*t+a) : ¬ p ∣ u := by
  rintro ⟨c,hc⟩
  obtain ⟨w,hw⟩ := zero
  have he : a = p*w-u*t := by omega
  apply h
  refine ⟨c*b-v*(w-c*t),?_⟩
  rw [he,hc]; ring

/-- Two histories with the same top row and determinant sign have initial
second slopes congruent modulo L. No coprimality of v and s is required. -/
theorem sameHistory (A B C D E F v s L x y : ℤ)
    (top : L = A*v + B*s) (left : x=C*v+D*s) (right : y=E*v+F*s)
    (hs : A*D-B*C=A*F-B*E)
    (det : A*D-B*C=1 ∨ A*D-B*C= -1)
    (xl : 0<x) (xh : x<L) (yl : 0<y) (yh : y<L) : x = y := by
  have h : L ∣ (A*D-B*C)*(x-y) := by
    refine ⟨C*F-D*E,?_⟩
    rw [top,left,right]
    calc
      _ = (A*v+B*s)*(C*F-D*E)+(A*D-B*C-(A*F-B*E))*(C*v+D*s) := by ring
      _ = _ := by rw [hs];ring
  rcases det with e|e <;> rw [e] at h <;>
    have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega) <;> omega

/-- Only three normalized slopes remain at a shared auxiliary prime. -/
theorem threeSlopes (a b h w c : ℕ) (cop : a.Coprime b)
    (pa : 0 < a) (pb : 0 < b) (oh : h%2=1) (ow : w%2=1)
    (eq : a*h+b*w=2*c)
    (rel : a+b=c ∨ a=b+c ∨ b=a+c) :
    b=1 ∨ b+1=c ∨ b=c+1 := by
  have small (s t l j : ℕ) (e : s*l+t*j=2*c)
      (r : s+t=c ∨ t=s+c) (ol : l%2=1) (oj : j%2=1)
      (le : s ≤ t) (ps : 0 < s) : s ∣ t := by
    by_cases same : s=t
    · rw [same]
    have hj : j=1 := by
      by_contra hn
      have := Nat.mul_le_mul_left t (show 3 ≤ j by omega)
      have hh := Nat.mul_le_mul_left s (show 1 ≤ l by omega)
      omega
    rw [hj,mul_one] at e
    rcases r with r|r
    · exact ⟨l-2, by rw [Nat.mul_sub]; omega⟩
    · exact ⟨l+2, by rw [Nat.mul_add]; omega⟩
  rcases le_total a b with h₁|h₂
  · have := cop.eq_one_of_dvd (small a b h w eq (by omega) oh ow h₁ pa)
    omega
  · exact .inl (cop.symm.eq_one_of_dvd (small b a w h (by omega) (by omega) ow oh h₂ pb))
#print axioms threeSlopes
#print axioms noTie
#print axioms unitSlope
#print axioms sameHistory
end FirstPrimes.RoughLift
