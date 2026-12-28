import FirstPrimes.RankFactors
import FirstPrimes.EarlyResidue

namespace FirstPrimes.SmallFactors
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.RankFactors FirstPrimes.EarlyResidue
open Finset FirstPrimes.CycloOrder
variable {P C : ℤ}

theorem twice (P C : ℤ) (m : ℕ) : U P C (m*2) = U P C m * V P C m := by
  rw [U_mul];simp [U]

theorem sixteen (a : Admissible P C) : A P C 16 = V P C 8 := by
  apply mul_left_cancel₀ (positive a.pos a.disc (by decide : 0<8)).ne'
  rw [← twice]
  change _ = U P C 16
  rw [factors a 8 (by decide),factors a 16 (by decide)]
  rw [show (8:ℕ).divisors.erase 1 = {2,4,8} by decide +kernel,
      show (16:ℕ).divisors.erase 1 = {2,4,8,16} by decide +kernel]
  simp;ring

theorem twenty (a : Admissible P C) : A P C 20 = V P C 2 ^ 4 - 5*C^2*V P C 2 ^ 2 + 5*(C^2)^2 := by
  have idv : V P C 10 = V P C 2 * (V P C 2 ^ 4 - 5*C^2*V P C 2 ^ 2 + 5*(C^2)^2) := by
    rw [show 10 = 2*5 by rfl,V_mul,V_five]
    ring
  apply mul_left_cancel₀ (mul_ne_zero (positive a.pos a.disc (by decide : 0<10)).ne'
    (positive a.pos a.disc (by decide : 0<4)).ne')
  calc
    _ = U P C 20 * U P C 2 := by
      rw [factors a 10 (by decide),factors a 4 (by decide),factors a 20 (by decide),factors a 2 (by decide)]
      rw [show (10:ℕ).divisors.erase 1 = {2,5,10} by decide +kernel,
          show (4:ℕ).divisors.erase 1 = {2,4} by decide +kernel,
          show (20:ℕ).divisors.erase 1 = {2,4,5,10,20} by decide +kernel,
          show (2:ℕ).divisors.erase 1 = {2} by decide +kernel]
      simp;ring
    _ = _ := by
      rw [show 20 = 10*2 by rfl,twice,show 4 = 2*2 by rfl,twice P C 2,idv]
      ring

theorem twentyfour (a : Admissible P C) : A P C 24 = V P C 4 ^ 2 - 3*C^4 := by
  have idv : V P C 12 = V P C 4 * (V P C 4 ^ 2 - 3*C^4) := by
    rw [show 12 = 4*3 by rfl,V_mul,show ∀ x y : ℤ, V x y 3 = x*(x^2+3*y) by intros;simp [V];ring]
    ring
  apply mul_left_cancel₀ (mul_ne_zero (positive a.pos a.disc (by decide : 0<12)).ne'
    (positive a.pos a.disc (by decide : 0<8)).ne')
  calc
    _ = U P C 24 * U P C 4 := by
      rw [factors a 12 (by decide),factors a 8 (by decide),factors a 24 (by decide),factors a 4 (by decide)]
      rw [show (12:ℕ).divisors.erase 1 = {2,3,4,6,12} by decide +kernel,
          show (8:ℕ).divisors.erase 1 = {2,4,8} by decide +kernel,
          show (24:ℕ).divisors.erase 1 = {2,3,4,6,8,12,24} by decide +kernel,
          show (4:ℕ).divisors.erase 1 = {2,4} by decide +kernel]
      simp;ring
    _ = _ := by
      rw [show 24 = 12*2 by rfl,twice,show 8 = 4*2 by rfl,twice P C 4,idv]
      ring

theorem no_five (a : Admissible P C) (y : ℕ) : part P C 20 ≠ 5*y^2 := by
  intro h
  have e : A P C 20 = 5*(y:ℤ)^2 := by unfold A;exact_mod_cast h
  rw [twenty a] at e
  exact five_exclusion a 0 y e

theorem by_residue (a : Admissible P C) {n : ℕ} (hn : 1<n)
    (r : (A P C n:ZMod 8) = 6 ∨ (A P C n:ZMod 8) = 7)
    (exclude : ∀ p : ℕ, p.Prime → p ≠ 2 → (p:ℤ) ∣ A P C n → ¬ p ∣ n) :
    ∃ p, OddAt P C p n := by
  have h : ¬ SquareClass 2 (part P C n) := by
    rintro ⟨y,t⟩
    have s : ∀ z : ZMod 8, z^2 ≠ 6 ∧ z^2 ≠ 7 ∧ 2*z^2 ≠ 6 ∧ 2*z^2 ≠ 7 := by decide +kernel
    obtain ⟨h1,h2,h3,h4⟩ := s y
    unfold A at r
    rcases t with t|t <;> rw [t] at r <;> push_cast at r
    · exact r.elim h1 h2
    · exact r.elim h3 h4
  obtain ⟨p,k,hp,ne,d,nd⟩ := outside_prime Nat.prime_two _ h
  have dv : (p:ℤ) ∣ A P C n := by
    unfold A
    exact_mod_cast dvd_trans (dvd_pow_self p (by omega : 2*k+1 ≠ 0)) d
  refine ⟨p,(TargetFactors.last_iff a hn (factors a)).mpr ⟨hp,exclude p hp ne dv,?_⟩⟩
  apply (exact_odd hp (show A P C n ≠ 0 by simpa [A] using (part_pos P C n).ne')).mp
  unfold A
  exact ⟨k,by exact_mod_cast d,by exact_mod_cast nd⟩

theorem at16 (a : Admissible P C) : ∃ p, OddAt P C p 16 := by
  apply by_residue a (by decide)
  · rw [sixteen a];exact Or.inr (trace_residue a 1)
  intro p hp ne _ d
  exact ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show p ∣ 2^4 from d)))

theorem at24 (a : Admissible P C) : ∃ p, OddAt P C p 24 := by
  apply by_residue a (by decide)
  · rw [twentyfour a];exact Or.inl (three_residue a 1)
  intro p hp ne dv d
  have dp := hp.dvd_mul.mp (show p ∣ 2^3*3 from d)
  have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (dp.resolve_left fun g => ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow g)))
  subst p
  haveI : Fact (Nat.Prime 3) := ⟨hp⟩
  have t := (order_test (p:=3) (factors a) (by decide : 1<24)
    (positive a.pos a.disc (by decide : 0<24)).ne' a.cop dv).2
  have lo := (hp.pow_dvd_iff_le_factorization (by decide : 24 ≠ 0)).mp
    (by decide : 3^1 ∣ (24:ℕ))
  have hi := mt (hp.pow_dvd_iff_le_factorization (by decide : 24 ≠ 0)).mpr
    (by decide : ¬3^2 ∣ (24:ℕ))
  rw [show (24:ℕ).factorization 3 = 1 by omega] at t
  exact (by decide : ¬(8 ∣ (3:ℕ)-1 ∨ 8 ∣ (3:ℕ)+1)) t

end FirstPrimes.SmallFactors
