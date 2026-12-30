import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace FirstPrimes.OppositeFraction

/-- A hit is an equality of residue classes up to simultaneous sign.
The second alternative represents a negative residue without truncating
a subtraction on the natural numbers. -/
def Hit (m a b x y : ℕ) : Prop :=
  a*x ≡ b*y [MOD m] ∨ m ∣ a*x+b*y

/-- On the odd list the integer test can pass m.  The first possible
nonzero multiple in a sum or difference is 2m. -/
theorem oddHit {m s x y : ℕ} (om : m%2=1) (os : s%2=1)
    (ox : x%2=1) (oy : y%2=1) (small : s*x+y<2*m) :
    Hit m s 1 x y ↔ s*x=y := by
  have ou : s*x%2=1 := by rw [Nat.mul_mod, os, ox]
  unfold Hit
  rw [Nat.ModEq, one_mul]
  have red (z : ℕ) (h : z<2*m) : z%m=if z<m then z else z-m := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega : m≤z), Nat.mod_eq_of_lt (by omega)]
  rw [red (s*x) (by omega), red y (by omega), Nat.dvd_iff_mod_eq_zero,
      red (s*x+y) small]
  split_ifs <;> omega

/-- Odd positions preserve the opposite parities. If the two absolute
products sum to less than the modulus, neither sign is possible. -/
theorem noHitSmall {m a b x y : ℕ} (pa : 0<a) (opp : a%2 ≠ b%2)
    (ox : x%2=1) (oy : y%2=1) (small : a*x+b*y<m) : ¬ Hit m a b x y := by
  rintro (plus|minus)
  · have eq := plus.eq_of_lt_of_lt (by omega) (by omega)
    have h := congrArg (· % 2) eq
    dsimp only at h
    rw [Nat.mul_mod, ox, Nat.mul_mod b, oy] at h
    simp at h
    exact opp h
  · have h := Nat.mul_pos pa (show 0<x by omega)
    exact small.not_ge (Nat.le_of_dvd (by omega) minus)

/-- No position in either odd list through X can participate in a hit. -/
theorem noUpperHit {m a b X : ℕ} (pa : 0<a) (opp : a%2 ≠ b%2)
    (small : (a+b)*X<m) :
    ∀ x y, x%2=1 → y%2=1 → x≤X → y≤X → ¬ Hit m a b x y := by
  intro x y ox oy ux uy
  apply noHitSmall pa opp ox oy
  rw [Nat.add_mul] at small
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left a ux)
    (Nat.mul_le_mul_left b uy)) small

/-- From a denominator immediately above M/s, construct the new numerator.
It is a unit at M by congruence and at the larger prime by size. -/
theorem oppositeUnit {M q b s : ℕ} (odd : M%2=1) (os : s%2=1)
    (prime : q.Prime) (cb : b.Coprime M) (cs : s.Coprime M) (bp : 0<b)
    (above : M<b*s) (aq : b*s-M<q) (bq : b<q) :
    let a := b*s-M
    0<a ∧ a%2 ≠ b%2 ∧ a ≡ b*s [MOD M] ∧
      a.Coprime (M*q) ∧ b.Coprime (M*q) := by
  let a := b*s-M
  have eq : a+M=b*s := Nat.sub_add_cancel above.le
  have ap : 0<a := by omega
  have opp : a%2 ≠ b%2 := by
    have h := congrArg (· % 2) eq
    dsimp only at h
    rw [Nat.mul_mod b,os] at h
    simp at h
    omega
  have rel : a ≡ b*s [MOD M] := by
    rw [←eq]
    simp [Nat.ModEq]
  have ca : a.Coprime M := by
    have ha : a.gcd M ∣ b*s :=
      (rel.dvd_iff (Nat.gcd_dvd_right a M)).mp (Nat.gcd_dvd_left a M)
    apply Nat.eq_one_of_dvd_one
    rw [← (cb.mul_left cs).gcd_eq_one]
    exact Nat.dvd_gcd ha (Nat.gcd_dvd_right a M)
  have smallUnit (u : ℕ) (up : 0<u) (uq : u<q) : u.Coprime q :=
    (prime.coprime_iff_not_dvd.mpr (fun h => uq.not_ge (Nat.le_of_dvd up h))).symm
  exact ⟨ap,opp,rel,ca.mul_right (smallUnit a ap aq),cb.mul_right (smallUnit b bp bq)⟩

/-- Combined arithmetic conclusion, before applying the overlap law. -/
theorem oppositeFraction {M q b s X : ℕ} (odd : M%2=1) (os : s%2=1)
    (prime : q.Prime) (cb : b.Coprime M) (cs : s.Coprime M) (bp : 0<b)
    (above : M<b*s) (aq : b*s-M<q) (bq : b<q)
    (small : (b*s-M+b)*X<M*q) :
    ∃ a : ℕ, a ≡ b*s [MOD M] ∧ a.Coprime (M*q) ∧ b.Coprime (M*q) ∧
      ∀ x y, x%2=1 → y%2=1 → x≤X → y≤X → ¬ Hit (M*q) a b x y := by
  obtain ⟨ap,opp,rel,ca,cb'⟩ := oppositeUnit odd os prime cb cs bp above aq bq
  exact ⟨b*s-M,rel,ca,cb',noUpperHit ap opp small⟩

/-- Any competing pair of opposite parity which agrees, up to sign,
with an odd/odd pair modulo M must pay the determinant size cost. -/
theorem determinantBound {M a b c d : ℕ} (pa : 0<a) (opp : a%2 ≠ b%2)
    (oc : c%2=1) (od : d%2=1)
    (agree : a*d ≡ b*c [MOD M] ∨ M ∣ a*d+b*c) : M ≤ a*d+b*c := by
  by_contra h
  exact noHitSmall pa opp od oc (by omega) agree

theorem heightBound {M a b c d B : ℕ} (pa : 0<a) (opp : a%2 ≠ b%2)
    (oc : c%2=1) (od : d%2=1)
    (agree : a*d ≡ b*c [MOD M] ∨ M ∣ a*d+b*c)
    (ua : a≤B) (ub : b≤B) (uc : c≤B) (ud : d≤B) : M ≤ 2*B^2 := by
  have h := determinantBound pa opp oc od agree
  have l := Nat.add_le_add (Nat.mul_le_mul ua ud) (Nat.mul_le_mul ub uc)
  rw [show 2*B^2=B*B+B*B by ring]
  exact h.trans l

theorem sumBound {M a b c d : ℕ} (pa : 0<a) (opp : a%2 ≠ b%2)
    (oc : c%2=1) (od : d%2=1)
    (agree : a*d ≡ b*c [MOD M] ∨ M ∣ a*d+b*c) : M < (a+b)*(c+d) := by
  have h := determinantBound pa opp oc od agree
  have ac := Nat.mul_pos pa (show 0<c by omega)
  rw [show (a+b)*(c+d)=a*d+b*c+a*c+b*d by ring]
  omega

#print axioms oddHit
#print axioms sumBound
#print axioms noHitSmall
#print axioms noUpperHit
#print axioms oppositeUnit
#print axioms oppositeFraction
#print axioms determinantBound
#print axioms heightBound
end FirstPrimes.OppositeFraction
