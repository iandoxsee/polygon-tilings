import LucasReduction

open OAI.NumberTheory.Vojta.Unbounded
open LayerPrimitive
namespace Granville

/-- Spell out the endpoint in terms of the recurrence, without a custom
prime predicate or a convention about the meaning of "primitive". -/
def NewPrime (P Q : ℤ) (n : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ ¬(p:ℤ) ∣ Q ∧ ¬(p:ℤ) ∣ P^2-4*Q ∧
    (∀ j, 0 < j → j < n → ¬(p:ℤ) ∣ U P Q j) ∧
    (p:ℤ) ∣ U P Q n ∧ ¬(p:ℤ)^2 ∣ U P Q n

lemma new_prime {P Q : ℤ} {n : ℕ} (hn : 3 < n) (h : LucasContact.SimpleWitness P Q n) :
    NewPrime P Q n := by
  obtain ⟨p,hp,hd,first,yes,twice⟩ := h
  have q : ¬(p:ℤ) ∣ Q := by
    intro bad
    apply LayerPrimitive.adj hp hd n yes
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [recU]
    exact Int.dvd_sub (dvd_mul_of_dvd_right yes _) (dvd_mul_of_dvd_left bad _)
  have pr : Nat.Prime p := Nat.prime_def.mpr hp
  have odd : Odd p := by
    apply pr.odd_of_ne_two
    intro e
    subst p
    have a := first 2 (by decide) (by omega)
    have b := first 3 (by decide) hn
    norm_num [U] at a b q
    have ap : ∃ x : ℤ, P = 2*x+1 := ⟨P/2,by omega⟩
    have aq : ∃ y : ℤ, Q = 2*y+1 := ⟨Q/2,by omega⟩
    obtain ⟨x,rfl⟩ := ap
    obtain ⟨y,rfl⟩ := aq
    have even : (2:ℤ) ∣ (2*x+1)*(2*x+1)-(2*y+1) :=
      ⟨2*x^2+2*x-y,by ring⟩
    omega
  exact ⟨p,pr,odd,q,hd,first,yes,twice⟩

theorem new_of_sharp (h : SharpHigherAbc) :
    ∃ N : ℕ, ∀ P Q, Admissible P Q → ∀ n : ℕ, N ≤ n → NewPrime P Q n := by
  obtain ⟨N,H⟩ := simple_of_sharp h
  exact ⟨max 4 N,fun P Q a n hn => new_prime (by omega) (H P Q a n (by omega))⟩

lemma of_roots {P Q : ℤ} (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsCoprime P Q)
    (a b : ℂ) (hs : (P:ℂ) = a+b) (ht : (Q:ℂ) = a*b)
    (nt : ∀ i : ℕ, 0 < i → (a/b)^i ≠ 1) : Admissible P Q := by
  have hb : b ≠ 0 := right_ne_zero_of_mul (ht ▸ (show (Q:ℂ) ≠ 0 by exact_mod_cast hq) : a*b ≠ 0)
  have diff : a-b ≠ 0 := fun he => nt 1 (by decide) (by rw [pow_one,sub_eq_zero.mp he,div_self hb])
  refine ⟨hp,hq,cop,?_,?_⟩
  · have d : ((P^2-4*Q:ℤ):ℂ) = (a-b)^2 := by push_cast; rw [hs,ht]; ring
    have nz := d.symm ▸ (pow_ne_zero 2 diff : (a-b)^2 ≠ 0)
    exact_mod_cast nz
  intro i hi h0
  have e : (a-b)*(U P Q i:ℂ) = a^i-b^i := LucasContact.binet a b hs ht i
  rw [h0,Int.cast_zero,mul_zero] at e
  apply nt i hi
  rw [div_pow,sub_eq_zero.mp e.symm,div_self (pow_ne_zero _ hb)]

#print axioms new_of_sharp
#print axioms of_roots
end Granville

