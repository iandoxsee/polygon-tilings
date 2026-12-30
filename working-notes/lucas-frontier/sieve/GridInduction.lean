import GridLift

/-! Reduction at arbitrary exponents to squarefree bases and one repeated prime.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
variable {K : Type*} [Field K] [CharP K 2] {N M Q n p : ℕ}

/-- Divisors reached by removing only repeated prime factors. -/
def SameSupport (N n : ℕ) : Prop :=
  n ∣ N ∧ ∀ p : ℕ, p.Prime → p ∣ N → p ∣ n

def repeated (n p : ℕ) : Prop := p.Prime ∧ p^2 ∣ n

def strip (Q n : ℕ) := n / n.gcd Q

theorem SameSupport.lower (hn : SameSupport N n) (hp : repeated n p) :
    SameSupport N (n/p) := by
  have hd : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp.2
  refine ⟨(Nat.div_dvd_of_dvd hd).trans hn.1, ?_⟩
  intro r hr h
  have he := hn.2 r hr h
  rw [← Nat.mul_div_cancel' hd] at he
  rcases hr.dvd_mul.mp he with hrp|hrp
  · have eq := (Nat.prime_dvd_prime_iff_eq hr hp.1).mp hrp
    rw [eq]
    exact (Nat.dvd_div_iff_mul_dvd hd).mpr (by simpa [pow_two] using hp.2)
  · exact hrp

theorem stripCompatible (hN : N=M*Q) (cop : M.Coprime Q)
    (hn : 0<n) (hd : n ∣ N) : (strip Q n).Coprime (n.gcd Q) := by
  have hc := Nat.gcd_pos_of_pos_left Q hn
  have hg := Nat.gcd_dvd_left n Q
  have ht : strip Q n ∣ M := by
    apply (Nat.coprime_div_gcd_div_gcd hc).dvd_of_dvd_mul_right
    rw [Nat.div_dvd_iff_dvd_mul hg hc]
    rw [mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_right n Q)]
    rwa [hN] at hd
  exact (cop.of_dvd_left ht).of_dvd_right (Nat.gcd_dvd_right _ _)

theorem stripLower (Q : ℕ) (hd : p ∣ n) :
    lowerPeriod n p (n.gcd Q) = strip Q (n/p) := by
  unfold lowerPeriod strip
  rw [← Nat.gcd_assoc, Nat.gcd_eq_left (Nat.div_dvd_of_dvd hd)]

def GridExcludes (K : Type*) [Field K] (n L p : ℕ) (g : ℕ → K) : Prop :=
  ∀ t : ℕ, 0<t → t<p → ¬Meets n L (F K n (candidate n p t)) g

/-- The one-prime grid assumption is used only at conductors with precisely
one repeated prime. The two-prime case uses no grid or coefficient bound. -/
theorem allExponents (ho : Odd N) (hN : N=M*Q) (cop : M.Coprime Q)
    (base : ∀ d, SameSupport N d → (∀ p, ¬ repeated d p) →
      ExtremeOnly K d (strip Q d))
    (grid : ∀ d, SameSupport N d → ∀ p, repeated d p →
      (∀ r, repeated d r → p=r) → GridExcludes K d (strip Q d) p 0)
    (hs : SameSupport N n) : ExtremeOnly K n (strip Q n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have odd := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr ho).of_dvd_right hs.1)
    have decomp : n = strip Q n * n.gcd Q :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have rel := stripCompatible hN cop odd.pos hs.1
    have lower (p : ℕ) (hp : repeated n p) :
        ExtremeOnly K (n/p) (lowerPeriod n p (n.gcd Q)) := by
      have hd : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp.2
      rw [stripLower Q hd]
      exact ih _ (Nat.div_lt_self odd.pos hp.1.one_lt) (hs.lower hp)
    by_cases ex : ∃ p, repeated n p
    · obtain ⟨p,hp⟩ := ex
      by_cases one : ∀ r, repeated n r → p=r
      · intro k hk hit
        by_contra! inter
        obtain ⟨t,ht,htp,eq⟩ := gridReduction (u := fun _ _ => 0)
          odd decomp rel hp.1 hp.2 (lower p hp) hk inter.1 inter.2 (Or.inl hit)
        rw [eq] at hit
        exact grid n hs p hp one t ht htp hit
      push Not at one
      obtain ⟨r,hr,ne⟩ := one
      exact liftExtreme odd decomp rel hp.1 hr.1 ne hp.2 hr.2 (lower p hp) (lower r hr)
    · exact base n hs (fun p hp => ex ⟨p,hp⟩)

end FirstPrimes.Spacing
