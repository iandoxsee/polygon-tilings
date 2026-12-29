import PadeTails

/-! Finite polynomial identities for the exact indices in the square-index
argument. The same sign of y is used for both approximations at a place. -/

namespace FirstPrimes.PadeDet
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def value (x : K) (P : ℚ[X]) := P.eval₂ (Rat.castHom K) x
def numerator (a b : ℕ) (x : K) := (ZA a b).eval₂ (Int.castRingHom K) x
def denominator (a b : ℕ) (x : K) := (ZB a b).eval₂ (Int.castRingHom K) x
def error (a b : ℕ) (x y : K) := numerator a b x - y*denominator a b x

theorem integer_value (P : ℤ[X]) (x : K) :
    value x (castPoly P) = P.eval₂ (Int.castRingHom K) x := by
  rw [value,castPoly,eval₂_map]
  have e : (Rat.castHom K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by
    ext z
    simp
  rw [e]

theorem geometric_value (N : ℕ) (x : K) :
    value x (geometric N) = ∑ j ∈ Finset.range (N+1), x^j := by
  change (eval₂RingHom (Rat.castHom K) x) (geometric N) = _
  rw [geometric,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow]
  exact congrArg (fun a : K => a ^ i) (eval₂_X (Rat.castHom K) x)

/-- One exact identity controls the error with either sign. -/
theorem multiplied_error (N a b t : ℕ) (x y : K)
    (hy : y^2 = value x (geometric N)) (ht : t ≤ N+1)
    {S R : ℚ[X]} (hs : (G N)^2 - geometric N = X^(N+1)*S)
    (hr : residual a b N = X^t*R) :
    let g := value x (G N)
    error a b x y * (g+y) = x^t *
      (value x R * (g+y) + denominator a b x * x^(N+1-t) * value x S) := by
  let g := value x (G N)
  have sq : g^2-y^2 = x^(N+1)*value x S := by
    rw [hy]
    have e := congrArg (value x) hs
    unfold value at e
    rw [eval₂_sub,eval₂_pow,eval₂_mul,eval₂_pow,eval₂_X] at e
    exact e
  have err : numerator a b x - denominator a b x * g = x^t * value x R := by
    rw [residual] at hr
    have e := congrArg (value x) hr
    simp only [value,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X] at e
    unfold numerator denominator
    rw [← integer_value (ZA a b) x,← integer_value (ZB a b) x]
    exact e
  dsimp only
  change error a b x y * (g+y) = x^t *
      (value x R * (g+y) + denominator a b x * x^(N+1-t) * value x S)
  calc
    _ = (numerator a b x - denominator a b x * g) * (g+y) +
        denominator a b x * (g^2 - y^2) := by unfold error;ring
    _ = _ := by
      rw [err,sq,show x^(N+1) = x^t*x^(N+1-t) by rw [←pow_add,Nat.add_sub_of_le ht]]
      ring

theorem estimate_identity (N a b t : ℕ) (S : ℚ[X]) (hs : (G N)^2-geometric N = X^(N+1)*S)
    (hab : b ≤ a) (ha : a ≤ N) (ht : t ≤ a+b+1) (hN : t ≤ N+1) :
    ∃ R, Controlled R (2*N) (spanBound N * height a b) ∧
      ∀ x y : K, y^2 = value x (geometric N) →
        error a b x y * (value x (G N)+y) = x^t *
          (value x R * (value x (G N)+y) + denominator a b x * x^(N+1-t) * value x S) := by
  obtain ⟨R,hr,hc⟩ := residual_tail a b N t hab ha ht hN
  exact ⟨R,hc,fun x y h => multiplied_error _ _ _ _ x y h hN hs hr⟩


/-- One of the two exact errors is nonzero at any nonzero argument.
The two tail estimates will have exactly the same exponent t. -/
theorem indices (p : ℕ) (hp : 5 ≤ p) (x y : K) (hx : x ≠ 0) :
    let N := p-1
    let b := N/4
    let a := N/2+b
    let t := a+b-1
    (t ≤ p ∧ p ≤ t+4 ∧ 4*a ≤ 3*p) ∧
    (error a b x y ≠ 0 ∨ error (a-1) (b-1) x y ≠ 0) := by
  dsimp only
  refine ⟨by omega,?_⟩
  by_contra! bad
  let b := (p-1)/4
  let a := (p-1)/2+b
  have hb : 1 ≤ b := by unfold b;omega
  have ha : 1 ≤ a := by unfold a;omega
  apply integer_adjacent (a-1) (b-1) (by unfold a;omega) x y hx
  · rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb]
    exact sub_eq_zero.mp bad.1
  · exact sub_eq_zero.mp bad.2

def TailAt (N a b t : ℕ) (S : ℚ[X]) (K : Type*) [Field K] [CharZero K] : Prop :=
  ∃ R, Controlled R (2*N) (spanBound N * height a b) ∧
    ∀ x y : K, y^2 = ∑ j ∈ Finset.range (N+1), x^j →
      error a b x y * (value x (G N)+y) = x^t *
        (value x R * (value x (G N)+y) + denominator a b x * x^(N+1-t) * value x S)

theorem tail_at (N a b t : ℕ) (S : ℚ[X]) (hs : (G N)^2-geometric N = X^(N+1)*S)
    (hab : b ≤ a) (ha : a ≤ N) (ht : t ≤ a+b+1) (hN : t ≤ N+1) :
    TailAt N a b t S K := by
  obtain ⟨R,hr,he⟩ := estimate_identity (K:=K) N a b t S hs hab ha ht hN
  exact ⟨R,hr,fun x y h => he x y (by rw [geometric_value];exact h)⟩

/-- Finite substitution for the analytic tail at the precise degrees in
the square-index argument. Uniform in x, y and the choice of sign. -/
theorem common_tail (K : Type*) [Field K] [CharZero K] (p : ℕ) (hp : 5 ≤ p) :
    let N := p-1
    let b := N/4
    let a := N/2+b
    let t := a+b-1
    ∃ S, Controlled S (2*N) (spanBound N) ∧
      TailAt N a b t S K ∧ TailAt N (a-1) (b-1) t S K := by
  obtain ⟨S,hs,hc⟩ := sqrt_tail (p-1)
  refine ⟨S,hc,?_,?_⟩
  all_goals apply tail_at _ _ _ _ _ hs <;> omega

end
end FirstPrimes.PadeDet
#print axioms FirstPrimes.PadeDet.multiplied_error
#print axioms FirstPrimes.PadeDet.indices
#print axioms FirstPrimes.PadeDet.common_tail
