import FourNeighbors

/-! Reciprocity at the test primes followed by the neighboring contradiction. -/
namespace FirstPrimes.FourNeighbors
open FirstPrimes.Lucas
variable {q : ℕ} [Fact q.Prime] {P Q x A y : ℤ} {k : ℕ}

/-- At every prime divisor of |x|, require that the divisor is odd and
the test integer A is a nonzero square modulo that divisor. -/
def Tested (A x : ℤ) : Prop :=
  x ≠ 0 ∧ ∀ l : ℕ, l.Prime → l ∣ x.natAbs →
    l ≠ 2 ∧ (A : ZMod l) ≠ 0 ∧ IsSquare (A : ZMod l)

theorem remove_square {l : ℕ} [Fact l.Prime] {u : ℤ}
    (h : legendreSym l (u*y^2) = 1) : legendreSym l u = 1 := by
  have hn : (y:ZMod l) ≠ 0 := by
    intro he
    have hz : legendreSym l (u*y^2) = 0 := (legendreSym.eq_zero_iff l _).mpr (by
      rw [Int.cast_mul,Int.cast_pow,he];ring)
    omega
  rw [legendreSym.mul,legendreSym.sq_one' l hn,mul_one] at h
  exact h

theorem Tested.clean_pos (h : Tested A x) (hq : q % 8 = 5) (ha : A = (q:ℤ)*y^2) :
    Clean q x := by
  refine ⟨h.1,?_⟩
  intro l hl hd
  letI : Fact l.Prime := ⟨hl⟩
  obtain ⟨ho,hn,hs⟩ := h.2 l hl hd
  have ht := (legendreSym.eq_one_iff l hn).mpr hs
  rw [ha] at ht
  rw [←legendreSym.quadratic_reciprocity_one_mod_four (by omega : q%4=1) ho]
  exact remove_square ht

theorem Tested.clean_neg (h : Tested A x) (hq : q % 8 = 3) (ha : A = -(q:ℤ)*y^2) :
    Clean q x := by
  refine ⟨h.1,?_⟩
  intro l hl hd
  letI : Fact l.Prime := ⟨hl⟩
  obtain ⟨ho,hn,hs⟩ := h.2 l hl hd
  have ht := (legendreSym.eq_one_iff l hn).mpr hs
  rw [ha] at ht
  have he := remove_square ht
  rw [show -(q:ℤ)=(-1)*(q:ℤ) by ring,legendreSym.mul,legendreSym.at_neg_one ho] at he
  have hm := (Nat.Prime.mod_two_eq_one_iff_ne_two hl).mpr ho
  rcases (show l%4=1 ∨ l%4=3 by omega) with hr|hr
  · rw [ZMod.χ₄_nat_one_mod_four hr,one_mul] at he
    rw [legendreSym.quadratic_reciprocity_one_mod_four hr (by omega : q ≠ 2)]
    exact he
  rw [ZMod.χ₄_nat_three_mod_four hr,neg_one_mul] at he
  rw [legendreSym.quadratic_reciprocity_three_mod_four hr (by omega : q%4=3)]
  exact he

theorem tests_forward (hq : q % 8 = 5) (ha : A = (q:ℤ)*y^2)
    (hp : 0 < P) (ht : Tested A P) (hu : (q:ℤ) ∣ U P (-Q) k)
    (h₁ : Tested A (V P (-Q) k)) (h₂ : Tested A (V P (-Q) (k+1))) : False :=
  forward hq ((ht.clean_pos hq ha).pos_sym hp) hu (h₁.clean_pos hq ha) (h₂.clean_pos hq ha)

theorem tests_backward {D : ℤ} (hq : q % 8 = 3) (ha : A = -(q:ℤ)*y^2)
    (hp : 0 < P) (hd : P^2-4*Q < 0) (he : Q = 4*D)
    (ht : Tested A P) (hD : Tested A D)
    (hu : (q:ℤ) ∣ U P (-Q) (k+1))
    (h₁ : Tested A (V P (-Q) (k+1))) (h₂ : Tested A (V P (-Q) k))
    (h₃ : Tested A (U P (-Q) k)) : False := by
  have hd' : 0 < D := by nlinarith [sq_nonneg P]
  have hQ : legendreSym q Q = 1 := by
    rw [he,show (4:ℤ)=2*2 from by decide,legendreSym.mul,legendreSym.mul,
      two_negative (Or.inl hq),(hD.clean_neg hq ha).pos_sym hd']
    norm_num
  exact backward hq hp hd ((ht.clean_neg hq ha).pos_sym hp) hQ hu
    (h₁.clean_neg hq ha) (h₂.clean_neg hq ha) (h₃.clean_neg hq ha)

end FirstPrimes.FourNeighbors
