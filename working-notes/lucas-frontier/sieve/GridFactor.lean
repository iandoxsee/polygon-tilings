import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

/-!
The quarter-interval parity term is additive on odd products.
The residual factors on opposite corners of a divisor rectangle
have the same product.

Ian Doxsee used Astra 6.3 extensively in this project.
-/

namespace FirstPrimes.Spacing

private lemma bitTable : ∀ x y : Fin 8, x.val % 2 = 1 → y.val % 2 = 1 →
    ((x.val * y.val + 1) / 4) % 2 = ((x.val + 1) / 4 + (y.val + 1) / 4) % 2 := by
  decide

private lemma bitMod (n : ℕ) : ((n + 1) / 4) % 2 = ((n % 8 + 1) / 4) % 2 := by omega

private lemma bitMul (K : Type*) [Field K] [CharP K 2] {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    (((x * y + 1) / 4 : ℕ) : K) = (((x + 1) / 4 : ℕ) : K) + (((y + 1) / 4 : ℕ) : K) := by
  rw [← Nat.cast_add, CharP.natCast_eq_natCast_mod K 2 ((x * y + 1) / 4),
    CharP.natCast_eq_natCast_mod K 2 ((x + 1) / 4 + (y + 1) / 4)]
  congr 1
  rw [Nat.odd_iff] at hx hy
  have tab := bitTable ⟨x % 8, by omega⟩ ⟨y % 8, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  dsimp at tab
  rw [bitMod (x * y), Nat.mul_mod, ← bitMod ((x % 8) * (y % 8)), tab, Nat.add_mod,
    ← bitMod x, ← bitMod y, ← Nat.add_mod]

private def residual (a n : ℕ) := n / n.gcd a

private lemma residualMul (k m a : ℕ) (hm : 0 < m) :
    residual a (k * m) = residual (a / m.gcd a) k * residual a m := by
  have hc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left a hm)
  have h : Nat.gcd (k * m) a = Nat.gcd k (a / m.gcd a) * m.gcd a := by
    calc
      _ = Nat.gcd ((k * (m / m.gcd a)) * m.gcd a) ((a / m.gcd a) * m.gcd a) := by
        rw [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left m a),
          Nat.div_mul_cancel (Nat.gcd_dvd_right m a)]
      _ = _ := by rw [Nat.gcd_mul_right, hc.gcd_mul_right_cancel]
  unfold residual
  rw [h, Nat.div_mul_div_comm (Nat.gcd_dvd_left k _) (Nat.gcd_dvd_left m _)]

private lemma residualCoprime {p r : ℕ} (a : ℕ) (hc : Nat.Coprime p r) :
    residual a (p * r) = residual a p * residual a r := by
  unfold residual
  rw [Nat.gcd_comm (p * r), hc.gcd_mul, Nat.gcd_comm a p, Nat.gcd_comm a r,
    Nat.div_mul_div_comm (Nat.gcd_dvd_left p _) (Nat.gcd_dvd_left r _)]

/-- The parity contribution of an individual conductor. -/
def gridFactor (K : Type*) [Field K] (a n : ℕ) : K := (((n / Nat.gcd n a + 1) / 4 : ℕ) : K)

/-- The four contributions obtained by deleting two distinct prime factors cancel. -/
theorem fourTerms (K : Type*) [Field K] [CharP K 2] {N p r : ℕ} (a : ℕ)
    (hN : Odd N) (hp : Nat.Prime p) (hr : Nat.Prime r) (hne : p ≠ r)
    (hpd : p ∣ N) (hrd : r ∣ N) :
    gridFactor K a N + gridFactor K a (N / p) + gridFactor K a (N / r) +
      gridFactor K a (N / p / r) = 0 := by
  have hc := (Nat.coprime_primes hp hr).mpr hne
  obtain ⟨m, rfl⟩ := hc.mul_dvd_of_dvd_of_dvd hpd hrd
  have hpdiv : p * r * m / p = r * m := by rw [mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hrdiv : p * r * m / r = p * m := by rw [mul_comm p r, mul_assoc, Nat.mul_div_cancel_left _ hr.pos]
  rw [hpdiv, hrdiv, Nat.mul_div_cancel_left _ hr.pos]
  have hm := hN.of_dvd_nat (dvd_mul_left m (p * r))
  have hpr : Odd (p * m) := hN.of_dvd_nat (by exact ⟨r, by ring⟩)
  have hrp : Odd (r * m) := hN.of_dvd_nat (by exact ⟨p, by ring⟩)
  have hres : residual a (p * r * m) * residual a m = residual a (r * m) * residual a (p * m) := by
    rw [residualMul (p * r) m a hm.pos, residualMul r m a hm.pos, residualMul p m a hm.pos,
      residualCoprime _ hc]
    ring
  have ho : ∀ {n : ℕ}, Odd n → Odd (residual a n) :=
    fun {n} hn => hn.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n a))
  have he : gridFactor K a (p * r * m) + gridFactor K a m =
      gridFactor K a (r * m) + gridFactor K a (p * m) := by
    exact (bitMul K (ho hN) (ho hm)).symm.trans (by rw [hres, bitMul K (ho hrp) (ho hpr)]; rfl)
  calc
    _ = (gridFactor K a (p * r * m) + gridFactor K a m) +
        (gridFactor K a (r * m) + gridFactor K a (p * m)) := by ring
    _ = 0 := by rw [he, CharTwo.add_self_eq_zero]

end FirstPrimes.Spacing
