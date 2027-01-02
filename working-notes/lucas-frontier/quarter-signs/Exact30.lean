import Rigid30
import External30

namespace Granville.Digit30
open Audit28 Audit27 LayerPrimitive OldBound Finset ExceptionAudit Permutation29

variable {P Q S : ℤ} {n p m : ℕ} {f h : ℕ → ℤ}

/-- At fixed P, any one marked prime and the common primitive part leave
at most four coefficients on a residue class, irrespective of height. -/
theorem at_most_four (hp : Admissible P Q) (hn : 30<n) (pr : Nat.Prime p)
    (hit : p ∣ payload P Q n) (A : Finset ℤ)
    (ok : ∀ S ∈ A, Admissible P S ∧ (p:ℤ) ∣ S-Q ∧ payload P S n = m) :
    A.card ≤ 4 := by
  have h12 : 12<n := by omega
  obtain ⟨C,size,allowed⟩ := four n h12
  have lift (S : ℤ) (a : S ∈ A) :
      ∃ c : ℤ, c ∈ C ∧ ∃ f, Signed P S f ∧ f n = c*m := by
    obtain ⟨hs,_,e⟩ := ok S a
    obtain ⟨f,s⟩ := signed_exists hs hn
    obtain ⟨c,t,r⟩ := corrected hs h12 s
    exact ⟨c,allowed _ t,f,s,by rwa [e] at r⟩
  choose! c hc z using lift
  refine le_trans (card_le_card_of_injOn c (fun u hu => hc u hu) ?_) size
  intro u hu v hv same
  obtain ⟨f,s,e⟩ := z u hu
  obtain ⟨g,t,w⟩ := z v hv
  obtain ⟨hs,r,_⟩ := ok u hu
  obtain ⟨ht,l,_⟩ := ok v hv
  have a := (keep hp ht h12 (Nat.prime_def.mp pr) l).mpr hit
  exact rigidity ht h12 pr a t s (by simpa using dvd_sub r l) (by rw [e,w,same])

/-- The period of the extra exactness test can be multiplied by any
known coprime congruence on the remaining factor. -/
lemma remainder_gap {D H a : ℕ} (dp : 0<D) (cp : H.Coprime m)
    (d : (m:ℤ)^a ∣ (D:ℤ)-1) (period : H ∣ D-1) :
    D=1 ∨ 1+H*m^a ≤ D := by
  by_cases h : D=1
  · exact Or.inl h
  have t : m^a ∣ D-1 := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow,Nat.cast_sub dp,Nat.cast_one]
    exact d
  have b := Nat.le_of_dvd (show 0<D-1 by omega) ((cp.pow_right a).mul_dvd_of_dvd_of_dvd period t)
  exact Or.inr (by omega)

/-- Exactness from the signed leading digits, with no factorization of
the remaining part. H may be 1 if no other congruence is known. -/
theorem exact_window {D H a : ℕ} (hp : Admissible P Q) (hn : 30<n)
    (hit : m ∣ payload P Q n) (s : Signed P Q f)
    (eq : payload P Q n = m^2 * D)
    (cp : H.Coprime m) (period : H ∣ D-1)
    (bound : payload P Q n < m^2 * (1+H*m^a)) :
    ∃ c : ℤ, Allowed n c ∧ f n = c * payload P Q n ∧
      ((m:ℤ)^(2+a) ∣ U P Q n - (m:ℤ)^2*c*earlier f n ↔ D=1) := by
  have h12 : 12<n := by omega
  obtain ⟨c,u,e⟩ := corrected hp h12 s
  refine ⟨c,u,e,?_⟩
  have mp : 0<m := pos hp h12 hit
  have dp : 0<D := Nat.pos_of_mul_pos_left (eq ▸ Rigidity29.payload_positive hp hn :
    0 < m^2 * D)
  have gc : IsCoprime (m:ℤ) c := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    apply Nat.coprime_of_dvd
    intro q r qm qc
    have off := (prime_data hp h12 (Nat.prime_def.mp r) (dvd_trans qm hit)).1
    rcases u with one|cand
    · rw [one] at qc
      exact r.not_dvd_one qc
    exact off (dvd_trans qc cand.2.1)
  have ac := gc.mul_right (unitEarlier hp h12 hit s (le_refl n))
  have formula : U P Q n - (m:ℤ)^2*c*earlier f n =
      (m:ℤ)^2 * ((c*earlier f n)*((D:ℤ)-1)) := by
    rw [split_signed s (by omega),e,eq,Nat.cast_mul,Nat.cast_pow]
    ring
  rw [formula,pow_add,mul_dvd_mul_iff_left (show (m:ℤ)^2 ≠ 0 by positivity)]
  constructor
  · intro h
    have d := (ac.pow_left (m:=a)).dvd_of_dvd_mul_left h
    rcases remainder_gap dp cp d period with y|y
    · exact y
    rw [eq] at bound
    exact False.elim ((not_le.mpr bound) (Nat.mul_le_mul_left _ y))
  · intro h
    simp [h]

#print axioms at_most_four
#print axioms remainder_gap
#print axioms exact_window
end Granville.Digit30
