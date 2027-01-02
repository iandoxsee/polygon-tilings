import PriceReview

/- Arithmetic of the two Riemann–Hurwitz counts.
   No assertion that a geometric map has been constructed. -/
noncomputable section
namespace Granville.HeightBypass
open Real PriceReview OAI.NumberTheory.Lucas

/-- a and d are map degrees, t the number of discounted target points.
    z is the fiber count above 0 and infinity. u and v count simple and
    double points over the t targets. r is extra ramification elsewhere. -/
structure Counts (a d t cost : ℝ) where
  z : ℝ
  u : ℝ
  v : ℝ
  r : ℝ
  genus : ℝ
  sites : ℝ
  fibers : u + 2*v = a*t
  cover : 2*genus - 2 = -2*a + (2*a - z) + v + r
  second : 3*d - sites ≤ 2*d + 2*genus - 2
  charge : sites - z - u/2 + r ≤ cost

variable {a d t cost : ℝ}

theorem floorCost (c : Counts a d t cost) : d - a*t/2 ≤ cost := by
  linarith only [c.fibers,c.cover,c.second,c.charge]

theorem fixed (c : Counts a d t cost) (ha : 0 < a)
    (fit : cost ≤ 0.802*d) : d/a ≤ (250/99)*t := by
  rw [div_le_iff₀ ha]
  linarith only [floorCost c,fit]

theorem variableScale (c : Counts a d t cost) (ha : 0 < a) (hd : 0 < d)
    (p : Setup) (fit : cost ≤ (0.982 - 18*p.eps)*d) :
    d/a < (250/9)*t := by
  rw [div_lt_iff₀ ha]
  linarith only [floorCost c,fit,mul_pos p.pos hd]

/-- Exact additional height allowance W is explicit. -/
theorem logFloor (c : Counts a d t cost) (ha : 0 < a) (hd : 0 < d)
    (p : Setup) (fit : cost ≤ (0.982 - 18*p.eps)*d)
    {h W : ℝ} (hh : 0 < h) (height : p.H ≤ d/a*h + W) :
    1000*(base:ℝ)^10000 < log ((250/9)*t*h + W) := by
  apply lt_of_le_of_lt (unavoidable p).2.2
  exact log_lt_log p.H_pos (height.trans_lt
    (add_lt_add_left (mul_lt_mul_of_pos_right (variableScale c ha hd p fit) hh) W))

#print axioms floorCost
#print axioms fixed
#print axioms variableScale
#print axioms logFloor
end Granville.HeightBypass
