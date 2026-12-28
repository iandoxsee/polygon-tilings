import FirstPrimes.FiveFamily
import FirstPrimes.Signatures
import FirstPrimes.UnitBound

/-! Only the principal ideal ring hypothesis remains in the norm obstruction. -/
namespace FirstPrimes.Conductor25
open FirstPrimes.Index25 (O)
open FirstPrimes.Signatures FirstPrimes.UnitBound FirstPrimes.NormBridge
open FirstPrimes.FiveFamily FirstPrimes.Powers FirstPrimes.Lucas

theorem positive_unit_square [IsIntegrallyClosed O] : UnitSquares := by
  obtain ⟨r,hr,rep,H⟩ := bound
  obtain ⟨σ,hs⟩ := all_patterns
  let s := fun i : Codes r => fun j => bit (σ j) (rep i)
  have equal (x : Oˣ) (i : Codes r) (v : Oˣ) (h : x = rep i * v^2) :
      s i = fun j => bit (σ j) x := by
    funext j
    dsimp only [s]
    rw [h, bit_mul, bit_square, add_zero]
  have sur : Function.Surjective s := by
    intro b
    obtain ⟨u,hu⟩ := hs b
    obtain ⟨i,v,hv⟩ := H u
    exact ⟨i,(equal u i v hv).trans hu⟩
  have le : Fintype.card (Codes r) ≤ Fintype.card (Fin 10 → Bit) := by
    simp only [Codes, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Bit, ZMod.card]
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2) hr))
      (by decide)
  have inj := ((Fintype.bijective_iff_surjective_and_card s).mpr
    ⟨sur, le.antisymm (Fintype.card_le_of_surjective s sur)⟩).1
  intro u pos
  obtain ⟨i,v,hv⟩ := H u
  obtain ⟨j,w,hw⟩ := H 1
  have hij : i = j := by
    apply inj
    rw [equal u i v hv, equal 1 j w hw]
    funext k
    rw [bit_one]
    exact if_neg (pos _).not_gt
  subst j
  have he : u = (v / w)^2 := by
    have hrp : rep i = (w^2)⁻¹ := by
      calc
        rep i = rep i * w^2 * (w^2)⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
        _ = _ := by rw [← hw, one_mul]
    rw [div_pow, div_eq_mul_inv, hv, hrp, mul_comm]
  exact ⟨↑(v/w), by rw [he, Units.val_pow_eq_pow_val]⟩

variable [IsPrincipalIdealRing O]

theorem two_signs (p c : ℤ) (cop : IsCoprime p c) (hp : 0 < p)
    (hd : 0 < p^2+4*c) (odd : Odd p) (hc : ¬ (4:ℤ) ∣ c) :
    Excluded (homogenized (p^2+2*c) c) ∧ Excluded (homogenized (p^2+2*c) (-c)) :=
  exclude_both positive_unit_square p c cop hp hd odd hc

theorem base_cases (p c : ℤ) (cop : IsCoprime p c) (hp : 0 < p)
    (hd : 0 < p^2+4*c) (odd : Odd p) (hc : ¬ (4:ℤ) ∣ c) :
    Factors p c 1 :=
  base positive_unit_square p c cop hp hd odd hc

theorem higher (p c : ℤ) (cop : IsCoprime p c) (hp : 0 < p)
    (hd : 0 < p^2+4*c) (odd : Odd p) (hc : Odd c) (i : ℕ) :
    ∃ a b : ℤ, U p c (5^i*25) = U p c (5^i*5)*a ∧
      V p c (5^i*25) = V p c (5^i*5)*b ∧
      (∀ z : ℤ, a ≠ z^2 ∧ a ≠ 5*z^2) ∧ (∀ z : ℤ, b ≠ z^2 ∧ b ≠ 5*z^2) :=
  all_powers positive_unit_square p c cop hp hd odd hc i

omit [IsPrincipalIdealRing O] in
theorem U_pos (p c : ℤ) (cop : IsCoprime p c) (hp : 0 < p)
    (hd : 0 < p^2+4*c) (i : ℕ) : 0 < U p c (5^i) := by
  induction i with
  | zero => simp [U]
  | succ i ih =>
    rw [pow_succ, U_five_step _ _ _ (show Odd (5:ℕ) by decide).pow]
    apply mul_pos ih
    obtain ⟨h,d,_⟩ := FiveFamily.iterate p c hp hd cop i
    have h2 := pow_pos h 2
    have h3 : 0 < (V p c (5^i))^2 + 3*c^(5^i:ℕ) := by linarith only [h2,d]
    linarith only [mul_pos h2 h3, sq_nonneg (c^(5^i:ℕ))]

omit [IsPrincipalIdealRing O] in
theorem double (p c : ℤ) (n : ℕ) : U p c (n*2) = U p c n * V p c n := by
  rw [U_mul]
  simp [U]

/-- The two atoms in U alone, with denominators cleared and proved positive. -/
theorem atoms (p c : ℤ) (cop : IsCoprime p c) (hp : 0 < p)
    (hd : 0 < p^2+4*c) (odd : Odd p) (hc : Odd c) (i : ℕ) :
    let m := 5^i
    0 < U p c (m*5) ∧ 0 < U p c (m*25)*U p c (m*10) ∧
    ∃ a b : ℤ, U p c (m*25) = U p c (m*5)*a ∧
      U p c (m*50)*U p c (m*5) = U p c (m*25)*U p c (m*10)*b ∧
      Excluded a ∧ Excluded b := by
  dsimp only
  obtain ⟨a,b,ha,hb,ea,eb⟩ := higher p c cop hp hd odd hc i
  have h5 := U_pos p c cop hp hd (i+1)
  have h25 := U_pos p c cop hp hd (i+2)
  have hv := (FiveFamily.iterate p c hp hd cop (i+1)).1
  rw [pow_succ] at h5 hv
  rw [pow_add, show (5:ℕ)^2 = 25 by decide] at h25
  have h10 : 5^i*10 = (5^i*5)*2 := by ring
  have h50 : 5^i*50 = (5^i*25)*2 := by ring
  rw [h10, h50, double, double]
  refine ⟨h5, mul_pos h25 (mul_pos h5 hv), a,b,ha,?_,ea,eb⟩
  rw [hb]
  ring

end FirstPrimes.Conductor25
