import FirstPrimes.Transfer
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! The adjacent-index obstruction in four-complex.md. We write Q with
the minus convention, so the recurrence files take -Q as second argument. -/
namespace FirstPrimes.FourNeighbors
open FirstPrimes.Lucas

variable {q : ℕ} [Fact q.Prime] {P Q x : ℤ} {j k : ℕ}

def Clean (q : ℕ) [Fact q.Prime] (x : ℤ) : Prop :=
  x ≠ 0 ∧ ∀ l : ℕ, l.Prime → l ∣ x.natAbs → legendreSym q l = 1

theorem symbols_of_factors (n : ℕ) (hn : 0 < n)
    (h : ∀ l : ℕ, l.Prime → l ∣ n → legendreSym q l = 1) :
    legendreSym q n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · simp [he]
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd he
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro he;rw [he,mul_zero] at hn;omega)
    have hsm := lt_mul_of_one_lt_left hm hp.one_lt
    have h' := ih m hsm hm (fun l hl hd => h l hl (dvd_mul_of_dvd_right hd p))
    rw [Nat.cast_mul,legendreSym.mul,h p hp (dvd_mul_right p m),h',one_mul]

theorem Clean.abs_sym (h : Clean q x) : legendreSym q |x| = 1 := by
  rw [← Int.natCast_natAbs]
  exact symbols_of_factors _ (Int.natAbs_pos.mpr h.1) h.2

theorem Clean.pos_sym (h : Clean q x) (hx : 0 < x) : legendreSym q x = 1 := by
  simpa only [abs_of_pos hx] using h.abs_sym

theorem Clean.neg_sym (h : Clean q x) (hx : x < 0) :
    legendreSym q x = legendreSym q (-1) := by
  have he : legendreSym q (-x) = 1 := by simpa only [abs_of_neg hx] using h.abs_sym
  conv_lhs => rw [show x = (-1)*(-x) by ring]
  rw [legendreSym.mul,he,mul_one]

theorem Clean.sign_sym (h : Clean q x) (he : legendreSym q (-1) = -1) :
    legendreSym q x = if 0 < x then 1 else -1 := by
  split
  · exact h.pos_sym ‹_›
  · exact (h.neg_sym (by have := h.1;omega)).trans he

theorem Clean.even_sym (h : Clean q x) (he : legendreSym q (-1) = 1) :
    legendreSym q x = 1 := by
  rcases lt_or_gt_of_ne h.1 with hneg|hpos
  · exact (h.neg_sym hneg).trans he
  exact h.pos_sym hpos

theorem sym_congr {x y : ℤ} (h : (x : ZMod q) = (y : ZMod q)) :
    legendreSym q x = legendreSym q y := by
  unfold legendreSym
  rw [h]

theorem two_negative (hq : q % 8 = 3 ∨ q % 8 = 5) : legendreSym q 2 = -1 := by
  apply (legendreSym.eq_neg_one_iff q).mpr
  rw [Int.cast_ofNat,ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)]
  omega

theorem forward (hq : q % 8 = 5) (hp : legendreSym q P = 1)
    (hu : (q:ℤ) ∣ U P (-Q) j)
    (ha : Clean q (V P (-Q) j)) (hb : Clean q (V P (-Q) (j+1))) : False := by
  have he : legendreSym q (-1) = 1 := by
    rw [legendreSym.at_neg_one (by omega : q ≠ 2)]
    exact ZMod.χ₄_nat_one_mod_four (by omega)
  have hu' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu
  have h := sym_congr (q := q) (x := 2*V P (-Q) (j+1)) (y := P*V P (-Q) j) (by
    rw [companion_step,Int.cast_add,Int.cast_mul (P^2+4*(-Q)),hu',mul_zero,add_zero])
  rw [legendreSym.mul,legendreSym.mul,two_negative (Or.inr hq),hb.even_sym he,
    hp,ha.even_sym he] at h
  norm_num at h

theorem backward (hq : q % 8 = 3) (hP : 0 < P) (hd : P^2-4*Q < 0)
    (hp : legendreSym q P = 1) (hQ : legendreSym q Q = 1)
    (hu : (q:ℤ) ∣ U P (-Q) (k+1))
    (ha : Clean q (V P (-Q) (k+1))) (hb : Clean q (V P (-Q) k))
    (hc : Clean q (U P (-Q) k)) : False := by
  have he : legendreSym q (-1) = -1 := by
    rw [legendreSym.at_neg_one (by omega : q ≠ 2)]
    exact ZMod.χ₄_nat_three_mod_four (by omega)
  have hu' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu
  have h₁ := sym_congr (q := q) (x := V P (-Q) k) (y := (-1)*P*U P (-Q) k) (by
    rw [trace_eq];push_cast;rw [hu'];ring)
  have h₂ := sym_congr (q := q) (x := V P (-Q) (k+1))
      (y := (-1)*2*Q*U P (-Q) k) (by
    rw [trace_eq,U.eq_3];push_cast;rw [hu'];ring)
  simp only [legendreSym.mul,he,hp,hQ,two_negative (Or.inl hq),
    ha.sign_sym he,hb.sign_sym he,hc.sign_sym he] at h₁ h₂
  have hstep := companion_step P (-Q) k
  rw [show P^2+4*(-Q)=P^2-4*Q by ring] at hstep
  have hna := ha.1
  have hnb := hb.1
  have hnc := hc.1
  by_cases h : 0 < U P (-Q) k
  · have h' : V P (-Q) k < 0 := by split_ifs at h₁ <;> omega
    have h'' : 0 < V P (-Q) (k+1) := by split_ifs at h₂ <;> omega
    linarith only [hstep,h'',mul_neg_of_pos_of_neg hP h',mul_neg_of_neg_of_pos hd h]
  have h' : 0 < V P (-Q) k := by split_ifs at h₁ <;> omega
  have h'' : V P (-Q) (k+1) < 0 := by split_ifs at h₂ <;> omega
  linarith only [hstep,h'',mul_pos hP h',mul_pos_of_neg_of_neg hd (show U P (-Q) k < 0 by omega)]

end FirstPrimes.FourNeighbors
