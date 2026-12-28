import FirstPrimes.RealPlace
import FirstPrimes.Descent

/-! The arithmetic step at indices 25 and 50, conditional on two global inputs. -/
namespace FirstPrimes.NormBridge
open FirstPrimes.Index25 (O θ index25 index50)
open FirstPrimes.Cyclic FirstPrimes.RealPlace FirstPrimes.Descent FirstPrimes.Powers
open Ideal
noncomputable section

def UnitSquares : Prop := ∀ u : Oˣ, Positive (u : O) → ∃ v : O, (u:O) = v^2

def Excluded (a : ℤ) : Prop := ∀ z : ℤ, a ≠ z^2 ∧ a ≠ 5*z^2

theorem remove_unit (units : UnitSquares) (b l s : O)
    (hb : Positive b) (hl : Positive l)
    (h : Ideal.span {l*s^2} = Ideal.span {b}) : ∃ t : O, b = l*t^2 := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  have pos : Positive (u:O) := by
    intro σ
    have e := hb σ
    rw [← hu, map_mul, map_mul, map_pow] at e
    exact pos_of_mul_pos_right e (mul_nonneg (hl σ).le (sq_nonneg _))
  obtain ⟨v, hv⟩ := units u pos
  exact ⟨s*v, by rw [← hu, hv, mul_pow, mul_assoc]⟩

theorem nonzero (x d : ℤ) (hx : Odd x) : homogenized x d ≠ 0 := by
  obtain ⟨a,ha⟩ := hx
  have h : (x:ZMod 2) = 1 := by
    rw [ha]
    push_cast
    rw [show (2:ZMod 2) = 0 by decide, zero_mul, zero_add]
  intro he
  have e := congrArg (Int.castRingHom (ZMod 2)) he
  unfold homogenized G at e
  simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat,
    Int.coe_castRingHom, h] at e
  exact (show ∀ t : ZMod 2, let g := 1^5 - 5*t^2*1^3 + 5*t^4*1
                            g^2 - t^5*g - t^10 ≠ 0 by decide) (d:ZMod 2) e

variable [IsPrincipalIdealRing O]

theorem reduce (units : UnitSquares) (x d : ℤ) (cop : IsCoprime x d) (hx : Odd x)
    (pos : Positive (B x d))
    (localTest : (∀ s : O, B x d ≠ s^2) ∧ (∀ s : O, B x d ≠ (2+θ)*s^2)) :
    Excluded (homogenized x d) := by
  intro z
  by_cases hz : z = 0
  · simpa [hz] using nonzero x d hx
  have hn := Int.natAbs_pos.mpr hz
  obtain ⟨s,hs⟩ : ∃ s : O, Ideal.span {s} = J x d z.natAbs :=
    ⟨_,Submodule.IsPrincipal.span_singleton_generator _⟩
  constructor
  · intro he
    have h := plain x d cop z.natAbs hn (by rwa [Int.natAbs_sq])
    rw [← hs, Ideal.span_singleton_pow] at h
    obtain ⟨t,ht⟩ := remove_unit units _ 1 s pos (fun σ => by rw [map_one]; exact zero_lt_one)
      (by rw [one_mul]; exact h)
    exact localTest.1 t (by rwa [one_mul] at ht)
  · intro he
    have h := twisted x d cop z.natAbs hn (by rwa [Int.natAbs_sq])
    rw [← hs, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton] at h
    obtain ⟨t,ht⟩ := remove_unit units _ _ _ pos positive_lambda h
    exact localTest.2 t ht

/-- Both signs, with the hypotheses of the 25 and 50 obstruction. -/
theorem exclude_both (units : UnitSquares) (p c : ℤ) (cop : IsCoprime p c)
    (hp : 0 < p) (hd : 0 < p^2+4*c) (odd : Odd p) (hc : ¬ (4:ℤ) ∣ c) :
    Excluded (homogenized (p^2+2*c) c) ∧ Excluded (homogenized (p^2+2*c) (-c)) := by
  have cop' : IsCoprime (p^2+2*c) c := cop.pow_left.add_mul_right_left 2
  have hx : Odd (p^2+2*c) := by
    have h : Odd (p^2) := odd.pow
    rw [Int.odd_iff] at h ⊢
    omega
  have h1 : B (p^2+2*c) c = (p:O)^2+c*(2-θ) := by unfold B; push_cast; ring
  have h2 : B (p^2+2*c) (-c) = (p:O)^2+c*(2+θ) := by unfold B; push_cast; ring
  obtain ⟨a,b⟩ := positive_elements p c hp hd
  constructor
  · apply reduce units _ _ cop' hx
    · rwa [h1]
    · rw [h1]
      exact index25 p c odd hc
  · apply reduce units _ _ cop'.neg_right hx
    · rwa [h2]
    · rw [h2]
      exact index50 p c odd hc

end
end FirstPrimes.NormBridge
