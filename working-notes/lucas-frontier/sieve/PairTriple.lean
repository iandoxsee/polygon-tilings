import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Ring

/-!
# The divisor 3 in the ε = +1 branch

Write A = Q^h and W = V_h². The tests X = W - 3A and Y = W - A
are ordered. Their characters force the reverse ordering. We isolate
the residue calculation from the hypothesis on the prime factors.
-/
namespace FirstPrimes.PairSpan.Triple

open NumberTheorySymbols

theorem at_three {q : ℕ} (hq : q % 4 = 1) (h3 : 3 ∣ q + 1) :
    J(3 | q) = -1 := by
  have ho : Odd (3 : ℕ) := Nat.odd_iff.mpr (by decide)
  have hx : J((q : ℤ) | 3) = J(-1 | 3) := jacobiSym.mod_left' (by omega)
  have qr := jacobiSym.quadratic_reciprocity_one_mod_four hq ho
  rw [hx, jacobiSym.at_neg_one ho,
    ZMod.χ₄_nat_three_mod_four (by decide : 3%4=3)] at qr
  simpa using qr.symm

/-- The two alternatives correspond to b = 0 and b = 1 respectively. -/
def Residues (q : ℕ) (A W : ℤ) : Prop :=
  (J(A | q) = 1 ∧ W ≡ 4*A [ZMOD (q:ℤ)]) ∨
  (J(A | q) = -1 ∧ W ≡ 0 [ZMOD (q:ℤ)])

theorem symbols {q : ℕ} {A W : ℤ} (hq : q % 4 = 1) (h3 : 3 ∣ q+1)
    (hr : Residues q A W) :
    J(W - 3*A | q) = 1 ∧ J(W - A | q) = -1 := by
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  have ht := at_three hq h3
  rcases hr with ⟨ha,e⟩|⟨ha,e⟩
  · rw [jacobiSym.mod_left' (b := q) (e.sub (Int.ModEq.refl (3*A))),
        jacobiSym.mod_left' (b := q) (e.sub (Int.ModEq.refl A)),
        show 4*A-3*A = A by ring, show 4*A-A = 3*A by ring,
        jacobiSym.mul_left, ht, ha]
    simp
  · rw [jacobiSym.mod_left' (b := q) (e.sub (Int.ModEq.refl (3*A))),
        jacobiSym.mod_left' (b := q) (e.sub (Int.ModEq.refl A)),
        zero_sub, zero_sub, jacobiSym.neg _ ho, jacobiSym.neg A ho,
        ZMod.χ₄_nat_one_mod_four hq, jacobiSym.mul_left, ht, ha]
    simp

theorem contradiction {q : ℕ} {A W : ℤ} (hq : q % 4 = 1) (h3 : 3 ∣ q+1)
    (ha : 0 < A) (hr : Residues q A W)
    (hx : (W - 3*A).sign = J(W - 3*A | q))
    (hy : (W - A).sign = J(W - A | q)) : False := by
  obtain ⟨sx,sy⟩ := symbols hq h3 hr
  have := Int.sign_eq_one_iff_pos.mp (hx.trans sx)
  have := Int.sign_eq_neg_one_iff_neg.mp (hy.trans sy)
  omega

/-- Condition (3) imposed at the prime divisors of the test value. -/
def PrimeTests (q : ℕ) (X : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ X.natAbs → J((p : ℤ) | q) = ZMod.χ₄ p

private theorem product {q n : ℕ} (hn : n ≠ 0)
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → J((p : ℤ) | q) = ZMod.χ₄ p) :
    J((n : ℤ) | q) = ZMod.χ₄ n := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simp [jacobiSym.one_left]
  | prime p hp => exact ht p hp (dvd_refl _)
  | mul a b ha hb =>
    have ea := ha (left_ne_zero_of_mul hn)
      (fun p hp hd => ht p hp (hd.trans (dvd_mul_right a b)))
    have eb := hb (right_ne_zero_of_mul hn)
      (fun p hp hd => ht p hp (hd.trans (dvd_mul_left b a)))
    rw [Nat.cast_mul, jacobiSym.mul_left, Nat.cast_mul, map_mul, ea, eb]

/-- Formula (4) when ε = +1 and the test integer is 1 modulo four. -/
theorem sign_test {q : ℕ} {X : ℤ} (hq : q % 4 = 1) (hx : X % 4 = 1)
    (ht : PrimeTests q X) : X.sign = J(X | q) := by
  have e := product (q := q) (n := X.natAbs) (by omega) ht
  by_cases hp : X > 0
  · rw [Int.natAbs_of_nonneg hp.le, ZMod.χ₄_nat_one_mod_four (by omega)] at e
    exact (Int.sign_eq_one_iff_pos.mpr hp).trans e.symm
  · have ho : Odd q := Nat.odd_iff.mpr (by omega)
    rw [Int.ofNat_natAbs_of_nonpos (by omega), jacobiSym.neg _ ho,
      ZMod.χ₄_nat_one_mod_four hq, one_mul, ZMod.χ₄_nat_three_mod_four (by omega)] at e
    exact (Int.sign_eq_neg_one_iff_neg.mpr (by omega)).trans e.symm

theorem no_triple {q : ℕ} {A W : ℤ} (hq : q % 4 = 1) (h3 : 3 ∣ q+1)
    (ha : 0 < A) (ha4 : A % 4 = 0) (hw : W % 4 = 1) (hr : Residues q A W)
    (hx : PrimeTests q (W - 3*A)) (hy : PrimeTests q (W - A)) : False :=
  contradiction hq h3 ha hr (sign_test hq (by omega) hx) (sign_test hq (by omega) hy)

/-- The power form uses V = V_h and both prime tests in a single hypothesis
on the product. The congruences and prime tests are inputs. -/
theorem no_triple_power {q h : ℕ} {Q V : ℤ} (hq : q % 4 = 1) (h3 : 3 ∣ q+1)
    (ho : Odd h) (hh : 2 ≤ h) (hQ : 0 < Q) (he : 2 ∣ Q) (hv : Odd V)
    (hr : (J(Q | q) = 1 ∧ V^2 ≡ 4*Q^h [ZMOD (q:ℤ)]) ∨
          (J(Q | q) = -1 ∧ V^2 ≡ 0 [ZMOD (q:ℤ)]))
    (ht : PrimeTests q ((V^2 - 3*Q^h)*(V^2 - Q^h))) : False := by
  have h4 : Q^h % 4 = 0 := by
    apply Int.emod_eq_zero_of_dvd
    exact (pow_dvd_pow_of_dvd he 2).trans (pow_dvd_pow Q hh)
  have hv4 : V^2 % 4 = 1 := by
    obtain ⟨k,hk⟩ := hv
    rw [hk, show (2*k+1)^2 = 1 + 4*(k^2+k) by ring, Int.add_mul_emod_self_left]
    decide
  have hs : Residues q (Q^h) (V^2) := by
    rcases hr with ⟨hc,e⟩|⟨hc,e⟩
    · exact Or.inl ⟨by rw [jacobiSym.pow_left, hc, one_pow],e⟩
    · exact Or.inr ⟨by rw [jacobiSym.pow_left, hc, ho.neg_one_pow],e⟩
  apply no_triple hq h3 (pow_pos hQ h) h4 hv4 hs
  · intro p hp hd
    apply ht p hp
    rw [Int.natAbs_mul]
    exact dvd_mul_of_dvd_left hd _
  · intro p hp hd
    apply ht p hp
    rw [Int.natAbs_mul]
    exact dvd_mul_of_dvd_right hd _

/-- Over any residue field let r = α/β, A = Q^h, V = V_h.
A common reduction of the two factors puts the order of r inside
6h, and inside 2h only in characteristic three. -/
theorem order_test {K : Type*} [Field K] {α β r A V : K} {h : ℕ}
    (hb : β ≠ 0) (hr : α = r*β) (hA : A = (α*β)^h) (hV : V = α^h + β^h)
    (ht : (V^2 - 3*A)*(V^2 - A) = 0) :
    r^(6*h) = 1 ∧ (r^(2*h) = 1 → (3 : K) = 0) := by
  let s := r^h
  have hp : s^4 + s^2 + 1 = 0 := by
    have hm : (s^4 + s^2 + 1)*(β^h)^4 = 0 := by
      apply Eq.trans _ ht
      simp only [hV,hA,hr,mul_pow]
      dsimp [s]
      ring
    exact (mul_eq_zero.mp hm).resolve_right (pow_ne_zero _ (pow_ne_zero _ hb))
  rw [mul_comm 6 h, pow_mul, mul_comm 2 h, pow_mul]
  change s^6 = 1 ∧ (s^2 = 1 → (3 : K) = 0)
  constructor
  · apply sub_eq_zero.mp
    rw [show s^6 - 1 = (s^2 - 1)*(s^4 + s^2 + 1) by ring, hp, mul_zero]
  · intro he
    rw [show s^4 = (s^2)^2 by ring, he] at hp
    exact (show (3 : K) = 1^2 + 1 + 1 by ring).trans hp

/-- The central congruence in each row of the table, in the residue field at q. -/
theorem power_test {K : Type*} [Field K] {α β r A V : K} {h : ℕ}
    (hr : α = r*β) (hA : A = (α*β)^h) (hV : V = α^h + β^h) :
    (r^h = 1 → V^2 = 4*A) ∧ (r^h = -1 → V^2 = 0) := by
  simp only [hV,hA,hr,mul_pow]
  constructor <;> intro he <;> rw [he] <;> ring

#print axioms contradiction
#print axioms no_triple
#print axioms no_triple_power
#print axioms order_test
#print axioms power_test

end FirstPrimes.PairSpan.Triple
