import FirstPrimes.NormBridge

/-! Substitution at arbitrary powers of five with all arithmetic hypotheses checked. -/
namespace FirstPrimes.FiveFamily
open Lucas Powers NormBridge
open FirstPrimes.Index25 (O)

/-- One substitution preserves positivity and coprimality even for negative c. -/
theorem step (x y : ℤ) (h : 0 < x) (d : 0 < x^2+4*y) (c : IsCoprime x y) :
    0 < V x y 5 ∧ 0 < (V x y 5)^2+4*y^5 ∧ IsCoprime (V x y 5) (y^5) := by
  rw [V_five]
  have h2 : 0 < x^2 := pow_pos h _
  have h4 : 0 < x^4 := pow_pos h _
  have hu : 0 < x^4 + 3*x^2*y + y^2 := by
    have hy : 0 < x^2+3*y := by linarith only [h2,d]
    linarith only [mul_pos h2 hy, sq_nonneg y]
  have hv : 0 < x^4 + 5*x^2*y + 5*y^2 := by
    linarith only [h4, mul_pos h2 d, sq_nonneg (x^2+4*y)]
  refine ⟨mul_pos h hv, ?_, ?_⟩
  · rw [show (x*(x^4+5*x^2*y+5*y^2))^2+4*y^5 =
        (x^2+4*y)*(x^4+3*x^2*y+y^2)^2 by ring]
    exact mul_pos d (pow_pos hu _)
  · apply IsCoprime.pow_right
    rw [show x*(x^4+5*x^2*y+5*y^2) = x^5 + (5*x^3+5*x*y)*y by ring]
    exact c.pow_left.add_mul_right_left _

theorem iterate (p c : ℤ) (hp : 0 < p) (hd : 0 < p^2+4*c) (cop : IsCoprime p c)
    (i : ℕ) :
    let x := V p c (5^i)
    let y := c^(5^i : ℕ)
    0 < x ∧ 0 < x^2+4*y ∧ IsCoprime x y := by
  induction i with
  | zero => simpa [V] using And.intro hp (And.intro hd cop)
  | succ i ih =>
    dsimp only
    rw [pow_succ, V_mul, (show Odd (5:ℕ) by decide).pow.neg_pow, neg_neg, pow_mul c]
    exact step _ _ ih.1 ih.2.1 ih.2.2

def Factors (p c : ℤ) (m : ℕ) : Prop :=
  ∃ a b : ℤ, U p c (m*25) = U p c (m*5)*a ∧ V p c (m*25) = V p c (m*5)*b ∧
    Excluded a ∧ Excluded b

variable [IsPrincipalIdealRing O]

theorem base (units : UnitSquares) (p c : ℤ) (cop : IsCoprime p c)
    (hp : 0 < p) (hd : 0 < p^2+4*c) (odd : Odd p) (hc : ¬ (4:ℤ) ∣ c) :
    Factors p c 1 := by
  unfold Factors
  rw [one_mul, one_mul]
  exact ⟨_, _, polynomial25 p c, polynomial50 p c, exclude_both units p c cop hp hd odd hc⟩

/-- At every index 25·5^i and 50·5^i, the two factors are neither squares nor
five times squares. The second factor is written as a quotient of traces. -/
theorem all_powers (units : UnitSquares) (p c : ℤ) (cop : IsCoprime p c)
    (hp : 0 < p) (hd : 0 < p^2+4*c) (odd : Odd p) (hc : Odd c) (i : ℕ) :
    Factors p c (5^i) := by
  obtain ⟨h1,h2,h3⟩ := iterate p c hp hd cop i
  have h4 : ¬ (4:ℤ) ∣ c^(5^i:ℕ) := by
    have he : Odd (c^(5^i:ℕ)) := hc.pow
    rw [Int.odd_iff] at he
    omega
  obtain ⟨a,b,ha,hb,hc'⟩ := base units _ _ h3 h1 h2 (odd_trace p c odd hc i) h4
  rw [one_mul, one_mul] at ha hb
  have ho : Odd ((5:ℕ)^i) := (show Odd (5:ℕ) by decide).pow
  refine ⟨a,b,?_,?_,hc'⟩
  · rw [U_mul, U_mul p c (5^i) 5, ho.neg_pow, neg_neg, ha, mul_assoc]
  · rw [V_mul, V_mul p c (5^i) 5, ho.neg_pow, neg_neg, hb]

end FirstPrimes.FiveFamily
