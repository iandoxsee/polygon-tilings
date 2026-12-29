import OrbitFamily

/-! A concrete family with a free integer parameter and ten arbitrary exponents.
The main theorem in OrbitFamily.lean permits a larger set of index primes. -/

namespace FirstPrimes.OddOrbit.Seven
open FirstPrimes.Lucas

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def bases : List ℕ := [2,3,5,11,17,47,59,61,73,89]

def exampleIndex (e : ℕ → ℕ) : ℕ :=
  (bases.map (fun p => p ^ e p)).prod

private theorem bases_allowed (p : ℕ) (hp : p ∈ bases) : allowed p := by
  simp only [bases,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨by decide,.inl ?_⟩
    intro i
    rw [Nat.cast_ofNat,legendreSym.at_two (by have := (show ∀ i, test i % 8=1 by decide) i; omega),
      ZMod.χ₈_nat_mod_eight,(show ∀ i, test i % 8=1 by decide) i]
    simp
  all_goals
    refine ⟨by decide,.inr ?_⟩
    norm_num [test]

theorem example_support (e : ℕ → ℕ) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ exampleIndex e) : allowed p := by
  obtain ⟨x,hx,hdiv⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  have hprime : b.Prime := (show ∀ t ∈ bases, Nat.Prime t by decide) b hb
  have eq := (hprime.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hdiv)
  exact eq ▸ bases_allowed b hb

/-- The two signs of the discriminant occur already at a=0 and a=-1. -/
theorem examples (a : ℤ) (e : ℕ → ℕ) (hn : 2 < exampleIndex e) :
    ∃ p, OddAt 1 (-(54990 + 126281681*a)) p (exampleIndex e) := by
  refine family isCoprime_one_left ?_ hn (example_support e)
  unfold Int.ModEq
  simp

end FirstPrimes.OddOrbit.Seven
