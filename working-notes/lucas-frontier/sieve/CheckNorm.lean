import NormSixteen

/-! One statement for both signs at valuation four.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.NormSixteen
open SplitLucas TargetEquivalence

/-- The sign of Q/16 modulo four determines the choice m or 2m.
The odd squarefree parts of the indicated quantities must divide m. -/
theorem signed {P Q q : ℤ} {m : ℕ}
    (co : P.gcd Q=1) (hd : 4*Q<P^2) (shape : Q=16*q) (odd : Odd q)
    (hm : 3<m) (om : Odd m) (sf : Squarefree m) (deg : 4 ∣ m.totient)
    (support : ∃ (D : ℕ) (u : ℤ), D ∣ m ∧ Odd u ∧ |q|=(D:ℤ)*u^2)
    (extra : Q<0 → ∃ (E : ℕ) (t : ℤ), E ∣ m ∧ Odd t ∧ P^2-4*Q=(E:ℤ)*t^2) :
    let n := if q%4=1 then m else 2*m
    ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ ℓ ∣ (P^2-4*Q).natAbs ∧
      (∀ j : ℕ, ℓ ∣ (W P Q j).natAbs ↔ n ∣ j) ∧
      Odd ((W P Q n).natAbs.factorization ℓ) := by
  obtain ⟨D,u,dd,hu,eq⟩ := support
  have reduced : |q|%4 = (D:ℤ)%4 := by
    have := CycloFixed.odd8 (Int.odd_iff.mp hu)
    rw [eq,Int.mul_emod,show u^2 % 4 = 1 by omega,mul_one,Int.emod_emod]
  have := Int.odd_iff.mp odd
  change Witness P Q (if q%4=1 then m else 2*m)
  rcases lt_or_ge q 0 with h|h
  · obtain ⟨E,t,ed,ht,delta⟩ := extra (by omega)
    rw [abs_of_neg h] at eq reduced
    have s : Q= -16*(D:ℤ)*u^2 := by rw [mul_assoc,←eq,shape];ring
    split
    · exact negative_odd hm om sf deg co hd dd hu (by omega) s ed ht delta
    · exact negative_twice hm om sf deg co hd dd hu (by omega) s ed ht delta
  · rw [abs_of_nonneg h] at eq reduced
    have s : Q=16*(D:ℤ)*u^2 := by rw [mul_assoc,←eq,shape]
    split
    · exact positive_odd hm om sf deg co hd dd hu (by omega) s
    · exact positive_twice hm om sf deg co hd dd hu (by omega) s

theorem example_both {m : ℕ} (hm : 3<m) (om : Odd m) (sf : Squarefree m) (h3 : 3 ∣ m) :
    Witness 47 48 (2*m) ∧ Witness 47 (-48) m := by
  have deg : 4 ∣ m.totient := by
    obtain ⟨k,rfl⟩ := h3
    have ck := Nat.coprime_of_squarefree_mul sf
    have ok := Nat.odd_iff.mp ((Nat.odd_mul.mp om).2)
    have ek := Nat.totient_even (show 2 < k by omega)
    rw [Nat.totient_mul ck, Nat.totient_prime Nat.prime_three]
    obtain ⟨j,hj⟩ := ek
    omega
  exact ⟨positive_twice (u:=1) hm om sf deg (by decide) (by decide) h3
      (by decide) (by decide) (by decide),
    negative_odd (u:=1) (t:=49) hm om sf deg (by decide) (by decide) h3
      (by decide) (by decide) (by decide) (one_dvd _) (by decide) (by decide)⟩

#print axioms signed
#print axioms example_both
end FirstPrimes.NormSixteen
