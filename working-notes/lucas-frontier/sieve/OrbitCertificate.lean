import OrbitWitness
import OrbitProduct

/-! Removing the divisor-product and nonvanishing premises of the orbit test.
The distinct prime list, stride and largest odd prime are obtained from n. -/

namespace FirstPrimes.OddOrbit
open FirstPrimes.Lucas FirstPrimes.CyclotomicChain

theorem last_odd_exists {n : ℕ} (hn : 0<n) : ∃ q, LastOdd q n := by
  let S := n.primeFactors.erase 2
  have hs (p : ℕ) : p ∈ S ↔ Nat.Prime p ∧ p%2=1 ∧ p ∣ n := by
    rw [show S = n.primeFactors.erase 2 by rfl, Finset.mem_erase,
      Nat.mem_primeFactors_of_ne_zero hn.ne']
    exact ⟨fun ⟨hne,hp,hd⟩ => ⟨hp,hp.eq_two_or_odd.resolve_left hne,hd⟩,
      fun ⟨hp,ho,hd⟩ => ⟨by omega,hp,hd⟩⟩
  by_cases ne : S.Nonempty
  · exact ⟨S.max' ne, .inr ((hs _).mp (S.max'_mem ne)),
      fun p hp ho hd => S.le_max' p ((hs p).mpr ⟨hp,ho,hd⟩)⟩
  exact ⟨1, .inl rfl, fun p hp ho hd => False.elim (ne ⟨p,(hs p).mpr ⟨hp,ho,hd⟩⟩)⟩

/-- The only index is n. No separate factorization or nonzero-term
hypotheses are needed. Sufficient data include the character equations
on a set of indices that contains the divisors of n and is closed under
multiplication by those primes. -/
theorem certified {P Q : ℤ} {n : ℕ} {X I : Type*}
    (hn : 2<n) (cop : IsCoprime P (-Q))
    {h : X → X} {f : X → Bool} (ho : OddPeriod h) (hf : ¬ Invariant h f)
    (T : ℕ → X → X) (tag : ℕ → X) (valid : ℕ → Prop)
    (hvalid : ∀ j, j ∣ n → valid j)
    (hstep : ∀ p : ℕ, p.Prime → p ∣ n → ContainsStep h (T p))
    (htags : ∀ p : ℕ, p.Prime → p ∣ n →
      ∀ j, valid j → valid (p*j) ∧ tag (p*j) = T p (tag j))
    (rot : I → X → X) (l : I → ℕ) [∀ i, Fact (l i).Prime]
    (hl : ∀ i, l i % 8 = 1)
    (hrot : ∀ i, ∀ p : ℕ, p.Prime → p ∣ n → ∀ x, rot i (T p x) = T p (rot i x))
    (hcover : ∀ x y, ∃ i, rot i x = y)
    (hrow : ∀ i, ∃ c b, ∀ j, valid j → legendreSym (l i) (U P (-Q) j) =
      sign (f (rot i (tag j))) * sign c * sign b ^ j)
    (hsplit : ∀ q, LastOdd q n → (∀ i, legendreSym (l i) q = 1) ∨
      ∃ i k, rot i = rot k ∧ legendreSym (l i) q ≠ legendreSym (l k) q) :
    ∃ p : ℕ, OddAt P (-Q) p n := by
  let ps := n.primeFactors.toList
  have hmem (p : ℕ) : p ∈ ps ↔ p.Prime ∧ p ∣ n := by
    simp only [ps,Finset.mem_toList,Nat.mem_primeFactors_of_ne_zero (by omega : n ≠ 0)]
  have hd : ps.prod ∣ n := by rw [show ps = n.primeFactors.toList by rfl,Finset.prod_toList]
                              exact Nat.prod_primeFactors_dvd n
  have hU : U P (-Q) n ≠ 0 := by
    intro eq
    obtain ⟨i,_⟩ := hcover (tag n) (tag n)
    obtain ⟨c,b,hr⟩ := hrow i
    have he := hr n (hvalid n dvd_rfl)
    rw [eq,legendreSym.at_zero] at he
    exact (mul_ne_zero (mul_ne_zero (sign_ne _) (sign_ne _)) (pow_ne_zero n (sign_ne b))) he.symm
  obtain ⟨q,hq⟩ := last_odd_exists (by omega : 0<n)
  exact orbit_witness (divisor_product P Q) hn hU cop hq ps (n/ps.prod)
    (Nat.mul_div_cancel' hd) (fun p hp => ((hmem p).mp hp).1)
    (Finset.nodup_toList _) (fun p hp pd => (hmem p).mpr ⟨hp,pd⟩)
    ho hf T tag valid (hvalid _ (Nat.div_dvd_of_dvd hd))
    (fun p hp => ((hmem p).mp hp).elim (hstep p))
    (fun p hp => ((hmem p).mp hp).elim (htags p))
    rot l hl (fun i p hp => ((hmem p).mp hp).elim (hrot i p))
    (hcover _) hrow (hsplit q hq)

end FirstPrimes.OddOrbit
