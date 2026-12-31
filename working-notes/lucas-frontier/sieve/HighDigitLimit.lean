import SplitUnitary

/-! A limit on recovering the trace digit by increasing dyadic precision.
For 32 ∣ Q the first split ratios are squares modulo every power of two.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.HighDigit

variable {R : Type} [CommRing R]

/-- Picard iteration for y²+y=x, starting at x. -/
def step (x : R) : ℕ → R
  | 0 => x
  | n+1 => x - step x n ^ 2

theorem error {x : R} (h : 2 ∣ x^2) (k : ℕ) :
    (2:R)^(k+1) ∣ step x k ^ 2 + step x k - x := by
  induction k with
  | zero =>
    rw [pow_one,step,add_sub_cancel_right]
    exact h
  | succ k ih =>
    let y := step x k
    let e := y^2 + y - x
    have d : (2:R)^(k+1) ∣ e := ih
    have two : (2:R) ∣ e :=
      dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) d
    have u : (2:R) ∣ e - 2*y := dvd_sub two (dvd_mul_right _ _)
    rw [pow_succ,step]
    convert mul_dvd_mul d u using 1
    unfold e y
    ring

theorem lift {x : R} (h : 2 ∣ x^2) (k : ℕ) :
    (2:R)^k ∣ (1 + 2*step x k)^2 - (1 + 4*x) := by
  have d := (pow_dvd_pow (2:R) (Nat.le_succ k)).trans (error h k)
  convert dvd_mul_of_dvd_right d (4:R) using 1
  ring

/-- Any pair of half-factors agree up to a square at arbitrary dyadic precision.
No sign, index, or root-of-unity hypothesis enters this obstruction. -/
theorem ratio {w c : R} (hw : (2:R) ∣ w^2 - 1) (hc : (2:R) ∣ c^2)
    (T U : R) (k : ℕ) :
    ∃ y : R, (2:R)^k ∣ (w+4*c*T) - (w+4*c*U)*y^2 := by
  let B := w+4*c*U
  obtain ⟨b,hb⟩ := hw
  have co : IsCoprime B (2:R) := by
    refine ⟨w, -(b+2*c*U*w), ?_⟩
    unfold B
    linear_combination hb
  obtain ⟨i,j,e⟩ := co.pow_right (n:=k)
  let x := i*c*(T-U)
  have hx : (2:R) ∣ x^2 := by
    unfold x
    rw [mul_pow,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc _) _
  obtain ⟨z,hz⟩ := lift hx k
  refine ⟨1+2*step x k,4*c*(T-U)*j - B*z,?_⟩
  change w+4*c*T-B*(1+2*step x k)^2 = _
  rw [show (1+2*step x k)^2 = 1+4*x+2^k*z by rw [←hz]; ring]
  unfold x
  calc
    _ = B + 4*c*(T-U)-B*(1+4*(i*c*(T-U))+2^k*z) := by unfold B; ring
    _ = _ := by linear_combination -4*c*(T-U)*e

theorem thirty_two [CharZero R] [IsDomain R] {Q : ℤ} {w c : R}
    (hw : (2:R) ∣ w^2 - 1) (hc : (4*c)^2 = (Q:R)) (hq : 32 ∣ Q)
    (T U : R) (k : ℕ) :
    ∃ y : R, (2:R)^k ∣ (w+4*c*T) - (w+4*c*U)*y^2 := by
  apply ratio hw _ T U k
  obtain ⟨r,hr⟩ := hq
  refine ⟨r,?_⟩
  rw [hr] at hc
  push_cast at hc
  apply mul_left_cancel₀ (show (16:R) ≠ 0 by norm_num)
  linear_combination hc

/-- Divisibility by nonzero rational integers descends to the fixed order. -/
private theorem fixed_dvd {F : Type} [CommRing F] [CharZero R] [IsDomain R]
    (j : F →+* R) (inj : Function.Injective j) (bar : R →+* R)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, j a = x)
    {x : F} {m : ℕ} (pos : 0 < m) (h : (m:R) ∣ j x) : (m:F) ∣ x := by
  obtain ⟨y,e⟩ := h
  have eq := congrArg bar e
  rw [(fixed _).mpr ⟨x,rfl⟩,map_mul,map_natCast,e] at eq
  obtain ⟨u,hu⟩ := (fixed y).mp (mul_left_cancel₀ (Nat.cast_ne_zero.mpr pos.ne') eq.symm)
  exact ⟨u,inj (by rw [map_mul,map_natCast,hu,e])⟩

/-- A quantitative obstruction inside the real order, even when the
individual factors c and T are anti-invariant. -/
theorem real_ratio {F : Type} [CommRing F] [CharZero R] [IsDomain R]
    (j : F →+* R) (inj : Function.Injective j) (bar : R →+* R)
    (fixed : ∀ x : R, bar x = x ↔ ∃ a : F, j a = x)
    {a b : F} {Q : ℤ} {w c T U : R}
    (hw : (2:R) ∣ w^2 - 1) (hc : (4*c)^2 = (Q:R)) (hq : 32 ∣ Q)
    (ha : j a = w+4*c*T) (hb : j b = w+4*c*U) (k : ℕ) :
    ∃ y : F, (2:F)^k ∣ a - b*y^2 := by
  have b2 : (2:F) ∣ b^2 - 1 := by
    suffices h : ((2:ℕ):R) ∣ j (b^2-1) by
      simpa using fixed_dvd j inj bar fixed (by decide : 0 < 2) h
    rw [map_sub,map_one,map_pow,hb]
    obtain ⟨x,hx⟩ := hw
    refine ⟨x+4*c*U*w+8*c^2*U^2,?_⟩
    push_cast
    linear_combination hx
  have ab : (4:F) ∣ a - b := by
    have h : ((4:ℕ):R) ∣ j (a-b) := by
      rw [map_sub,ha,hb]
      refine ⟨c*(T-U),?_⟩
      push_cast
      ring
    simpa using fixed_dvd j inj bar fixed (by decide : 0 < 4) h
  obtain ⟨z,hz⟩ := ab
  have z2 : (2:F) ∣ z^2 := by
    have h : ((2:ℕ):R) ∣ j (z^2) := by
      have e : 4*j z = 4*c*(T-U) := by
        have h' := congrArg j hz
        rw [map_mul,map_ofNat,map_sub,ha,hb] at h'
        linear_combination -h'
      obtain ⟨r,hr⟩ := hq
      rw [hr] at hc
      push_cast at hc
      refine ⟨r*(T-U)^2,?_⟩
      rw [map_pow]
      push_cast
      apply mul_left_cancel₀ (show (16:R) ≠ 0 by norm_num)
      linear_combination (4*j z + 4*c*(T-U))*e + (T-U)^2*hc
    simpa using fixed_dvd j inj bar fixed (by decide : 0 < 2) h
  obtain ⟨y,e⟩ := ratio b2 z2 1 0 k
  rw [mul_one,mul_zero,add_zero,show b+4*z=a by rw [←hz]; ring] at e
  exact ⟨y,e⟩

#print axioms thirty_two
#print axioms real_ratio
end FirstPrimes.HighDigit
