import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace FirstPrimes.RoughLift

/-- T is the absolute residue of the base, in units of d, on the nonzero
branch. C is the perturbation of a lifted slope. -/
structure Choice (g f C T : ℕ) : Prop where
  factor : T * C = 2*g
  kind : (T = 1 ∧ C = 2*g) ∨ (T = 2 ∧ C = g)
  pow : ∃ i : ℕ, C = 2^i
  even : C % 2 = 0
  big : 1 < C
  avoid : ¬ f ∣ C-1 ∧ ¬ f ∣ C+1

theorem chooseScale (g f : ℕ) (hg : ∃ i : ℕ, g = 2^i) (hf : f > 3) :
    ∃ C T, Choice g f C T := by
  obtain ⟨i, hi⟩ := hg
  have gp : 0 < g := hi ▸ Nat.two_pow_pos i
  by_cases good : ¬ f ∣ 2*g-1 ∧ ¬ f ∣ 2*g+1
  · exact ⟨2*g,1,by omega,.inl ⟨rfl,rfl⟩,⟨i+1,by rw [hi,pow_succ,Nat.mul_comm]⟩,
        by omega, by omega,good⟩
  have bad : f ∣ 2*g-1 ∨ f ∣ 2*g+1 := by
    by_contra h
    exact good ⟨fun a => h (.inl a),fun a => h (.inr a)⟩
  have g2 : g > 1 := by
    rcases bad with h|h <;> have := Nat.le_of_dvd (by omega) h <;> omega
  have ev : g%2=0 := by
    cases i with
    | zero => simp at hi; omega
    | succ i => rw [hi,pow_succ]; omega
  refine ⟨g,2,rfl,.inr ⟨rfl,rfl⟩,⟨i,hi⟩,ev,g2,?_⟩
  have small (n : ℕ) (hn : 0<n) (up : n≤3) (h : f ∣ n) : False := by
    have := Nat.le_of_dvd hn h
    omega
  constructor
  · intro h
    have hx : f ∣ 2*(g-1) := dvd_mul_of_dvd_right h 2
    rcases bad with hb|hb <;> exact small _ (by omega) (by omega) (Nat.dvd_sub hb hx)
  · intro h
    have hx : f ∣ 2*(g+1) := dvd_mul_of_dvd_right h 2
    rcases bad with hb|hb <;> exact small _ (by omega) (by omega) (Nat.dvd_sub hx hb)

/-- The required two congruences on R give a reduced residue class.
Obtaining a prime in an interval in that class is an analytic input. -/
theorem residueClass (g f C T : ℕ) (ch : Choice g f C T) (odd : f%2=1) :
    ∃ r : ℕ, r ≡ 1 [MOD 2*C] ∧ 2*r ≡ 1 [MOD f] ∧ r.Coprime (2*C*f) := by
  obtain ⟨i,hi⟩ := ch.pow
  have h2 : Nat.Coprime 2 f := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)
  have co : Nat.Coprime (2*C) f := h2.mul_left (hi ▸ h2.pow_left i)
  obtain ⟨r,hc,hr⟩ := Nat.chineseRemainder co 1 (f/2+1)
  have hf : 2*r ≡ 1 [MOD f] := by
    apply (hr.mul_left 2).trans
    rw [show 2*(f/2+1) = 1+f by omega]
    simp [Nat.ModEq]
  refine ⟨r,hc,hf,Nat.Coprime.mul_right ?_ ?_⟩
  · have h := (hc.dvd_iff (Nat.gcd_dvd_right r _)).mp (Nat.gcd_dvd_left r _)
    exact Nat.eq_one_of_dvd_one h
  · have h := (hf.dvd_iff (Nat.gcd_dvd_right r _)).mp
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left r _) 2)
    exact Nat.eq_one_of_dvd_one h

/-- If the lifted numerator also vanishes modulo R, the original odd
slope is C or -C modulo R. The zero base case is excluded here. -/
theorem exceptionalResidue (g f C T R d t u a : ℕ) (ch : Choice g f C T)
    (prime : R.Prime) (cd : 0 < T*d) (small : T*d < R) (cr : C<R)
    (base : R ∣ t ∨ t ≡ T*d [MOD R] ∨ R ∣ t+T*d)
    (initial : a = u*t+2*d*g ∨ a+2*d*g = u*t)
    (shared : R ∣ a) : u ≡ C [MOD R] ∨ R ∣ u+C := by
  letI : Fact R.Prime := ⟨prime⟩
  have nz : (↑(T*d) : ZMod R) ≠ 0 := fun h =>
    (Nat.not_le_of_lt small) (Nat.le_of_dvd cd ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have cp := ch.big
  have nzC : (↑C : ZMod R) ≠ 0 := fun h =>
    (Nat.not_le_of_lt cr) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have off : 2*d*g = C*(T*d) := by rw [← mul_assoc, Nat.mul_comm C T, ch.factor]; ring
  have ha := (ZMod.natCast_eq_zero_iff _ _).mpr shared
  have hprod : (↑u : ZMod R)*t = C*↑(T*d) ∨ (↑u : ZMod R)*t = -(C*↑(T*d)) := by
    rcases initial with h|h
    · rw [h,off,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at ha
      exact .inr (eq_neg_of_add_eq_zero_left ha)
    · rw [off] at h
      left
      have he := congrArg (Nat.cast : ℕ → ZMod R) h
      rw [Nat.cast_add,ha,zero_add,Nat.cast_mul,Nat.cast_mul] at he
      simpa only [Nat.cast_mul] using he.symm
  have hbase : (↑t : ZMod R) = ↑(T*d) ∨ (↑t : ZMod R) = -↑(T*d) := by
    rcases base with h|h|h
    · have ht := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [ht,mul_zero] at hprod
      exact False.elim ((mul_ne_zero nzC nz) (by simpa using hprod))
    · exact .inl ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h)
    · have ht := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [Nat.cast_add] at ht
      exact .inr (eq_neg_of_add_eq_zero_left ht)
  have hs : (↑u : ZMod R) = C ∨ (↑u : ZMod R) = -↑C := by
    rcases hbase with hb|hb <;> rw [hb] at hprod
    · exact hprod.imp (mul_right_cancel₀ nz) (fun e => mul_right_cancel₀ nz (by rw [neg_mul]; exact e))
    · rw [mul_neg, neg_inj, neg_eq_iff_eq_neg] at hprod
      exact hprod.symm.imp (mul_right_cancel₀ nz) (fun e => mul_right_cancel₀ nz (by rw [neg_mul]; exact e))
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_zero_iff, Nat.cast_add]
  exact hs.imp_right (fun h => by rw [h, neg_add_cancel])


theorem exceptionalShape (g R C u : ℕ) (ev : C%2=0) (cr : C<R)
    (odd : u%2=1) (lt : u<2*g*R) (res : u ≡ C [MOD R] ∨ R ∣ u+C) :
    ∃ j : ℕ, j%2=1 ∧ j<2*g ∧ (u=j*R+C ∨ u+C=j*R) := by
  have help (j : ℕ) (eq : u=j*R+C ∨ u+C=j*R) : j%2=1 ∧ j<2*g := by
    have hj : j%2=1 := by
      have hr : j*R%2=1 := by omega
      rw [Nat.mul_mod] at hr
      by_contra h
      rw [show j%2=0 by omega] at hr
      simp at hr
    refine ⟨hj,?_⟩
    by_contra h
    have h' := Nat.mul_le_mul_right R (show 2*g+1 ≤ j by omega)
    rw [Nat.add_mul,one_mul] at h'
    omega
  rcases res with res|res
  · have r := Nat.mod_eq_of_modEq res cr
    have hh := Nat.div_add_mod u R
    rw [r, Nat.mul_comm] at hh
    exact ⟨u/R, (help _ (.inl hh.symm)).1, (help _ (.inl hh.symm)).2, .inl hh.symm⟩
  · obtain ⟨j,hj⟩ := res
    rw [Nat.mul_comm] at hj
    exact ⟨j,(help j (.inr hj)).1,(help j (.inr hj)).2,.inr hj⟩

/-- The same progression works for the two bases t and t+2d. -/
theorem twoBases (g f C T R d W : ℕ) (ch : Choice g f C T) (co : W.Coprime R)
    (hd : 2*d ∣ W) (dr : d<R) :
    ∃ t : ℕ, t ≡ 1 [MOD W] ∧ ∀ b, b=t ∨ b=t+2*d →
      b ≡ 1 [MOD 2*d] ∧ (R ∣ b ∨ b ≡ T*d [MOD R] ∨ R ∣ b+T*d) := by
  obtain ⟨t,hw,ht⟩ := Nat.chineseRemainder co 1 (if T=1 then R-d else 0)
  refine ⟨t,hw,fun b hb => ⟨?_,?_⟩⟩
  · have h := hw.of_dvd hd
    rcases hb with rfl|rfl
    · exact h
    · simpa [Nat.ModEq] using h
  · rcases ch.kind with ⟨rfl,_⟩|⟨rfl,_⟩
    · simp only [if_true,one_mul] at *
      have hh : R ∣ t+d := by
        rw [← Nat.modEq_zero_iff_dvd]
        apply (ht.add_right d).trans
        rw [Nat.sub_add_cancel dr.le]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl R)
      rcases hb with rfl|rfl
      · exact .inr (.inr hh)
      · right; left
        have := (Nat.modEq_zero_iff_dvd.mpr hh).add_right d
        rwa [zero_add,show t+d+d=t+2*d by omega] at this
    · simp only [show ¬(2:ℕ)=1 by decide,if_false] at ht
      rcases hb with rfl|rfl
      · exact .inl (Nat.modEq_zero_iff_dvd.mp ht)
      · exact .inr (.inl (by simpa using ht.add_right (2*d)))

#print axioms chooseScale
#print axioms residueClass
#print axioms twoBases
#print axioms exceptionalResidue
#print axioms exceptionalShape
end FirstPrimes.RoughLift
