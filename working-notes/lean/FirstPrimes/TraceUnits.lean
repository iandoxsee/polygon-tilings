import FirstPrimes.Window
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Integer representatives of the real cyclotomic unit and its optional
conjugate. Negative multipliers are handled by the sign of u. -/
namespace FirstPrimes.TraceUnits
open FirstPrimes.Lucas FirstPrimes.CycloOrder FirstPrimes.SignAudit Finset

def E (t x u : ℤ) : ℤ :=
  u.sign * (1 + ∑ j ∈ range (u.natAbs/2), V t (-1) (x.natAbs*(j+1)))

def eval (t : ℤ) (m : ℕ) (both : Bool) (x u : ℤ) : ℤ :=
  E t x u * if both then E t (x*↑((m+1)/2)) u else 1

def sign (r : ZMod 2) : ℤ := if r=0 then 1 else -1

def Identity (m A : ℕ) : Prop :=
  ∃ (t : ℤ) (both : Bool), V t (-1) m ≡ 2 [ZMOD (A:ℤ)] ∧
    ∀ x u : ℤ, Odd x → ¬(m:ℤ) ∣ x → Odd u → u.natAbs.Coprime m →
      jacobiSym (eval t m both x u) A = sign (interval m (x*u) + interval m x)

variable {q d m : ℕ} {t x u : ℤ}

theorem freshman [Fact q.Prime] (t : ℤ) (n : ℕ) :
    V t (-1) (q*n) ≡ V t (-1) n [ZMOD (q:ℤ)] := by
  let K := AlgebraicClosure (ZMod q)
  obtain ⟨a,b,hs,ht⟩ := roots K t (-1)
  rw [← ZMod.intCast_eq_intCast_iff]
  apply (algebraMap (ZMod q) K).injective
  rw [map_intCast,map_intCast,mul_comm q n,(binet _ _ _ _ hs ht _).2,
    pow_mul,pow_mul,← add_pow_char,← (binet _ _ _ _ hs ht n).2,
    ← frobenius_def,map_intCast]

theorem iterate [Fact q.Prime] (t : ℤ) (b n : ℕ) :
    V t (-1) (q^b*n) ≡ V t (-1) n [ZMOD (q:ℤ)] := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact (freshman _ _).trans ih

theorem constant (h : V t (-1) d ≡ 2 [ZMOD (q:ℤ)]) (j : ℕ) (dv : d ∣ j) :
    V t (-1) j ≡ 2 [ZMOD (q:ℤ)] := by
  obtain ⟨k,rfl⟩ := dv
  rw [V_mul,neg_neg,one_pow]
  induction k using Nat.twoStepInduction with
  | zero => exact Int.ModEq.refl _
  | one => exact h
  | more k ih jh =>
    rw [V.eq_3]
    exact (h.mul jh).add (Int.ModEq.mul_left (-1) ih)

theorem at_multiple (h : V t (-1) d ≡ 2 [ZMOD (q:ℤ)]) (dv : (d:ℤ) ∣ x) (o : Odd u) :
    E t x u ≡ u [ZMOD (q:ℤ)] := by
  have odd : u.natAbs%2=1 := by
    rw [Int.odd_iff] at o
    omega
  rw [Int.natCast_dvd] at dv
  have e : u.sign * (1 + (u.natAbs/2:ℕ)* (2:ℤ)) = u := by
    rw [show 1 + (u.natAbs/2:ℕ)* (2:ℤ) = u.natAbs by omega,Int.sign_mul_natAbs]
  have c : (∑ j ∈ range (u.natAbs/2), V t (-1) (x.natAbs*(j+1))) ≡
      (u.natAbs/2:ℕ)* (2:ℤ) [ZMOD (q:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sum]
    calc
      _ = ∑ _ ∈ range (u.natAbs/2), ((2:ℤ):ZMod q) := by
        apply sum_congr rfl
        intro j _
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr
          (constant h _ (dvd_mul_of_dvd_left dv _))
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  exact (Int.ModEq.mul_left u.sign ((Int.ModEq.refl 1).add c)).trans (by rw [e])

theorem at_power [Fact q.Prime] (b : ℕ) (t x u : ℤ) :
    E t ((q:ℤ)^b*x) u ≡ E t x u [ZMOD (q:ℤ)] := by
  unfold E
  apply Int.ModEq.mul_left
  apply (Int.ModEq.refl 1).add
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sum,Int.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,mul_assoc]
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (iterate _ _ _)

theorem same [Fact q.Prime] (b m : ℕ) (both : Bool) (t x u : ℤ) :
    eval t m both ((q:ℤ)^b*x) u ≡ eval t m both x u [ZMOD (q:ℤ)] := by
  unfold eval
  apply (at_power b t x u).mul
  split
  · rw [mul_assoc];exact at_power _ _ _ _
  exact Int.ModEq.refl _

end FirstPrimes.TraceUnits
