import PrescribedRanks29

namespace Granville.Permutation29
open LayerPrimitive Audit28 Finset FiniteLucas

variable {P Q S : ℤ} {n p : ℕ}

def profile (P Q S : ℤ) (p e : ℕ) : Prop :=
  (p:ℤ) ∣ S-Q ∧ ∀ n : ℕ, 12<n →
    (p ∣ payload P S n ↔ p ∣ payload P Q n) ∧
    (p ∣ payload P S n →
      (p:ℤ)^(e+1) ∣ U P S n ∧ ¬(p:ℤ)^(e+2) ∣ U P S n)

/-- Arbitrarily large admissible representatives. No height theorem is needed
to prescribe first ranks and depths. -/
theorem realize (hp : Admissible P Q) (A : Finset ℕ)
    (pr : ∀ p ∈ A, Nat.Prime p) (e : ℕ → ℕ) (B : ℤ) :
    ∃ S : ℤ, B < S ∧ Admissible P S ∧ ∀ p ∈ A, profile P Q S p (e p) := by
  obtain ⟨a,h⟩ := progression hp A pr e
  have pos : 0 < modulus A e := by
    apply prod_pos
    intro p pp
    have q := (pr p pp).pos
    positivity
  have Pp := sq_pos_of_ne_zero hp.1
  let N := max B (P^2)
  let z := |N-(Q+P^2*a)|+1
  let S := Q+P^2*(a+modulus A e*z)
  have big : N < S := by
    have t : 1 ≤ P^2*modulus A e := by
      have : 0 < P^2*modulus A e := by positivity
      omega
    have eq := le_mul_of_one_le_left (by unfold z; positivity : 0 ≤ z) t
    have l : N-(Q+P^2*a) < z :=
      lt_of_le_of_lt (le_abs_self _) (by unfold z; omega)
    unfold S
    linarith only [eq,l]
  have g : P^2 < S := lt_of_le_of_lt (le_max_right _ _) big
  have cop : IsCoprime P S := by
    rw [show S=Q+(P*(a+modulus A e*z))*P by unfold S; ring]
    exact hp.2.2.1.add_mul_right_right _
  have adm : Admissible P S := by
    rw [admissible_iff]
    exact ⟨hp.1,by omega,Int.isCoprime_iff_nat_coprime.mp cop,by omega,g.ne⟩
  refine ⟨S,lt_of_le_of_lt (le_max_left _ _) big,adm,?_⟩
  intro p pp
  obtain ⟨sm,j⟩ := h z p pp
  refine ⟨sm,?_⟩
  intro n hn
  have law := keep hp adm hn (Nat.prime_def.mp (pr p pp)) sm
  exact ⟨law,fun u => exact_jet (pr p pp) (j n hn (law.mp u))⟩

/-- Even inside those residue classes the stronger rule can hold everywhere.
Only this step invokes the earlier effective coefficient theorem. -/
theorem realize_all (hp : Admissible P Q) (A : Finset ℕ)
    (pr : ∀ p ∈ A, Nat.Prime p) (e : ℕ → ℕ) (B : ℤ) :
    ∃ S : ℤ, B < S ∧ Admissible P S ∧ (∀ p ∈ A, profile P Q S p (e p)) ∧
      ∀ n : ℕ, 30<n → NewPrime P S n := by
  obtain ⟨S,l,a,h⟩ := realize hp A pr e (max B (↑(radius integerLimit ^ 2 : ℕ)))
  obtain ⟨b,r⟩ := max_lt_iff.mp l
  refine ⟨S,b,a,h,simple_all_indices a (Or.inr ?_)⟩
  exact_mod_cast r.trans_le (le_abs_self S) |>.trans_eq (Int.natCast_natAbs S).symm

/-- A single coefficient works for every index and simultaneously removes
all primes up through L from the possible odd witnesses at those indices. -/
theorem escape (hp : Admissible P Q) (L : ℕ) (B : ℤ) :
    ∃ S : ℤ, B < S ∧ Admissible P S ∧
    (∀ p : ℕ, Nat.Prime p → p ≤ L → profile P Q S p 1) ∧
    ∀ n : ℕ, 30 < n → NewPrime P S n ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ payload P S n →
        (∃ j : ℕ, (p:ℤ)^(2*j+1) ∣ U P S n ∧ ¬(p:ℤ)^(2*j+2) ∣ U P S n) → L < p := by
  let A := (range (L+1)).filter Nat.Prime
  have pr (p : ℕ) (h : p ∈ A) := (mem_filter.mp h).2
  obtain ⟨S,b,a,d,g⟩ := realize_all hp A pr (fun _ => 1) B
  have prof (p : ℕ) (pp : Nat.Prime p) (l : p ≤ L) : profile P Q S p 1 :=
    d p (mem_filter.mpr ⟨mem_range.mpr (by omega),pp⟩)
  refine ⟨S,b,a,prof,?_⟩
  intro n hn
  refine ⟨g n hn,?_⟩
  rintro p pp hit ⟨j,j1,j2⟩
  by_contra! l
  obtain ⟨sq,nc⟩ := ((prof p pp l).2 n (by omega)).2 hit
  by_cases z : j=0
  · subst j
    exact j2 sq
  exact nc (dvd_trans (pow_dvd_pow (p:ℤ) (by omega : 1+2 ≤ 2*j+1)) j1)

#print axioms realize
#print axioms realize_all
#print axioms escape
end Granville.Permutation29
