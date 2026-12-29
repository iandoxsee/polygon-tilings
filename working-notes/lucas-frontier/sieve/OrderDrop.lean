import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

/-! The local order step of the height argument. In the residue field
take x to be the reduced ratio and ζ a primitive r-th root. A factor of
x^t - ζ not giving order rt must occur at a smaller exponent t/p, for
a prime p dividing t but not r. We identify the precise lower factor. -/
namespace FirstPrimes.OrderDrop

variable {G : Type*} [CommGroup G] {x ζ η : G} {r t p : ℕ}

theorem drop (hr : 0 < r) (ord : orderOf ζ = r) (hit : x^t = ζ)
    (old : orderOf x ≠ r*t) :
    ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ ¬ p ∣ r ∧ x^(t/p*r) = 1 := by
  have d : orderOf x ∣ r*t := by
    rw [orderOf_dvd_iff_pow_eq_one, Nat.mul_comm, pow_mul, hit, ← ord]
    exact pow_orderOf_eq_one ζ
  obtain ⟨k, hk⟩ := d
  have kn : k ≠ 1 := fun h => old (by rw [hk, h, mul_one])
  obtain ⟨p,pp,pk⟩ := Nat.exists_prime_and_dvd kn
  have pd : orderOf x * p ∣ r*t := by
    rw [hk]
    exact Nat.mul_dvd_mul_left _ pk
  have pr : ¬ p ∣ r := by
    rintro ⟨a, ha⟩
    have od : orderOf x ∣ t*a := by
      apply Nat.dvd_of_mul_dvd_mul_right pp.pos
      rw [ha] at pd
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using pd
    rw [orderOf_dvd_iff_pow_eq_one, pow_mul, hit, ← orderOf_dvd_iff_pow_eq_one, ord] at od
    have ap : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [ha,h,mul_zero] at hr; exact Nat.lt_irrefl _ hr)
    have z := Nat.le_of_dvd ap od
    rw [ha] at z
    have bad : 1*a < p*a := Nat.mul_lt_mul_of_pos_right pp.one_lt ap
    rw [one_mul] at bad
    exact (Nat.not_lt_of_ge z) bad
  have pt : p ∣ t := (pp.dvd_mul.mp (dvd_trans (dvd_mul_left _ _) pd)).resolve_left pr
  refine ⟨p,pp,pt,pr,orderOf_dvd_iff_pow_eq_one.mp ?_⟩
  apply Nat.dvd_of_mul_dvd_mul_right pp.pos
  rw [Nat.mul_comm (t/p) r, Nat.mul_assoc, Nat.div_mul_cancel pt]
  exact pd

theorem lower_hit (pp : p.Prime) (pr : ¬ p ∣ r) (pt : p ∣ t)
    (low : x^(t/p*r) = 1) (hit : x^t = ζ)
    (ep : η^p = ζ) (er : η^r = 1) : x^(t/p) = η := by
  let y := x^(t/p) / η
  have a : orderOf y ∣ p := by
    rw [orderOf_dvd_iff_pow_eq_one]
    dsimp [y]
    rw [div_pow, ← pow_mul, Nat.div_mul_cancel pt, hit, ep, div_self']
  have b : orderOf y ∣ r := by
    rw [orderOf_dvd_iff_pow_eq_one]
    dsimp [y]
    rw [div_pow, ← pow_mul, low, er, div_self']
  have c := Nat.dvd_gcd a b
  rw [(pp.coprime_iff_not_dvd.mpr pr).gcd_eq_one] at c
  have eq := pow_orderOf_eq_one y
  rw [Nat.dvd_one.mp c, pow_one] at eq
  exact div_eq_one.mp eq

theorem full (hr : 0 < r) (ord : orderOf ζ = r) (hit : x^t = ζ)
    (sup : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ r) : orderOf x = r*t := by
  by_contra bad
  obtain ⟨p,pp,pt,pr,_⟩ := drop hr ord hit bad
  exact pr (sup p pp pt)

#print axioms drop
#print axioms lower_hit
#print axioms full
end FirstPrimes.OrderDrop
