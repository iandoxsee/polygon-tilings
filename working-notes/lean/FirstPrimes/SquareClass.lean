import FirstPrimes.Transfer

/-! Detect a prime of odd multiplicity outside one allowed prime, and
pass from a factor of a term to a primitive divisor. -/
namespace FirstPrimes.Lucas

def SquareClass (b n : ℕ) : Prop := ∃ y : ℕ, n = y^2 ∨ n = b*y^2

theorem outside_prime {b : ℕ} (hb : b.Prime) (n : ℕ) (h : ¬ SquareClass b n) :
    ∃ q k : ℕ, q.Prime ∧ q ≠ b ∧ q^(2*k+1) ∣ n ∧ ¬ q^(2*k+2) ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : n ≠ 0 := fun e => h ⟨0, Or.inl e⟩
    have h1 : n ≠ 1 := fun e => h ⟨1, Or.inl e⟩
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1
    by_cases eb : p = b
    · subst p
      obtain ⟨m,rfl⟩ := hpn
      have lt : m < b*m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero
        (fun e => hn (by rw [e,mul_zero]))) hb.one_lt
      have hm : ¬ SquareClass b m := by
        rintro ⟨y,e|e⟩
        · exact h ⟨y,Or.inr (by rw [e])⟩
        · exact h ⟨b*y,Or.inl (by rw [e];ring)⟩
      obtain ⟨q,k,hq,ne,d,nd⟩ := ih m lt hm
      have qb : ¬q ∣ b := fun bad => ((Nat.dvd_prime hb).mp bad).elim hq.ne_one ne
      exact ⟨q,k,hq,ne,dvd_mul_of_dvd_right d _,fun bad =>
        nd ((Nat.prime_iff.mp hq).pow_dvd_of_dvd_mul_left _ qb bad)⟩
    by_cases h2 : p^2 ∣ n
    · obtain ⟨m,rfl⟩ := h2
      have lt : m < p^2*m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero
        (fun e => hn (by rw [e,mul_zero]))) (one_lt_pow₀ hp.one_lt (by decide))
      have hm : ¬ SquareClass b m := by
        rintro ⟨y,e|e⟩
        · exact h ⟨p*y,Or.inl (by rw [e];ring)⟩
        · exact h ⟨p*y,Or.inr (by rw [e];ring)⟩
      obtain ⟨q,k,hq,ne,d,nd⟩ := ih m lt hm
      by_cases eq : q = p
      · subst q
        refine ⟨p,k+1,hp,ne,?_,?_⟩
        · rw [show 2*(k+1)+1 = 2+(2*k+1) by omega, pow_add]
          exact mul_dvd_mul_left _ d
        · rw [show 2*(k+1)+2 = 2+(2*k+2) by omega, pow_add]
          exact fun bad => nd (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) bad)
      have qp : ¬ q ∣ p^2 := fun bad =>
        ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow bad)).elim hq.ne_one eq
      exact ⟨q,k,hq,ne,dvd_mul_of_dvd_right d _,fun bad =>
        nd ((Nat.prime_iff.mp hq).pow_dvd_of_dvd_mul_left _ qp bad)⟩
    exact ⟨p,0,hp,eb,by simpa using hpn,h2⟩

theorem int_outside {b : ℕ} {a : ℤ} (hb : b.Prime) (h : ¬ SquareClass b a.natAbs) :
    ∃ q k : ℕ, q.Prime ∧ q ≠ b ∧ (q : ℤ)^(2*k+1) ∣ a ∧ ¬ (q : ℤ)^(2*k+2) ∣ a := by
  obtain ⟨q,k,hq,ne,d,nd⟩ := outside_prime hb _ h
  refine ⟨q,k,hq,ne,?_,?_⟩
  · rw [← Int.dvd_natAbs, ← Nat.cast_pow, Int.natCast_dvd_natCast]
    exact d
  · rw [← Int.dvd_natAbs, ← Nat.cast_pow, Int.natCast_dvd_natCast]
    exact nd

/-- It suffices to remove the discriminant and the terms attached to
maximal proper divisors. All remaining terms are handled by first_dvd. -/
theorem odd_factor {P C a B : ℤ} {N q k : ℕ} (hN : 0 < N) (hq : q.Prime)
    (fact : U P C N = B*a)
    (d : (q : ℤ)^(2*k+1) ∣ a) (nd : ¬ (q : ℤ)^(2*k+2) ∣ a)
    (good : ¬ (q : ℤ) ∣ (P^2 + 4*C)*B)
    (old : ∀ i : ℕ, 0 < i → i < N → i ∣ N → U P C i ∣ B) :
    OddAt P C q N := by
  have hit : (q : ℤ) ∣ U P C N := by
    rw [fact]
    exact dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self _ (by omega)) d) _
  have hD : ¬ (q : ℤ) ∣ P^2+4*C := fun h => good (dvd_mul_of_dvd_left h _)
  have hB : ¬ (q : ℤ) ∣ B := fun h => good (dvd_mul_of_dvd_right h _)
  refine ⟨⟨hq,hD,hit,?_⟩,k,?_,?_⟩
  · intro i hi hi' hf
    have H : ∃ r, 0 < r ∧ (q : ℤ) ∣ U P C r := ⟨i,hi,hf⟩
    have hr := Nat.find_spec H
    have ri : Nat.find H ≤ i := Nat.find_min' H ⟨hi,hf⟩
    have div := first_dvd hq (coprime_coefficient hq hD hN hit) hr.1 hr.2
      (fun j hj hj' bad => Nat.find_min H hj' ⟨hj,bad⟩) hit
    exact hB (dvd_trans hr.2 (old _ hr.1 (lt_of_le_of_lt ri hi') div))
  · rw [fact]
    exact dvd_mul_of_dvd_right d _
  · rw [fact]
    exact fun h => nd ((Nat.prime_iff_prime_int.mp hq).pow_dvd_of_dvd_mul_left _ hB h)

end FirstPrimes.Lucas
