import Digit30

namespace Granville.Digit30
open Audit28 Audit27 LayerPrimitive OldBound Finset ExceptionAudit Permutation29

variable {P Q S b : ℤ} {n m p : ℕ} {f : ℕ → ℤ}

theorem four (n : ℕ) (hn : 12<n) :
    ∃ A : Finset ℤ, A.card ≤ 4 ∧ ∀ c, Allowed n c → c ∈ A := by
  obtain ⟨r,hr⟩ : ∃ r : ℕ, ∀ t, LucasTwist.Candidate n t → t = r := by
    by_cases e : ∃ r, LucasTwist.Candidate n r
    · obtain ⟨r,a⟩ := e
      exact ⟨r,fun _ u => LucasTwist.unique hn u a⟩
    exact ⟨1,fun t u => False.elim (e ⟨t,u⟩)⟩
  refine ⟨{1,-1,(r:ℤ),-(r:ℤ)},?_,?_⟩
  · exact (card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ
        ((card_insert_le ..).trans (by simp)))))
  intro c h
  simp only [mem_insert,mem_singleton]
  rcases h with x|x
  · omega
  have := hr _ x
  omega

/-- Even when the tested primes all have even multiplicity,
one forbidden digit forces an odd prime off their support. -/
theorem outside (hp : Admissible P Q) (hs : Admissible P S) (hn : 30<n)
    (hit : m ∣ payload P Q n) (s : Signed P Q f)
    (sm : (m:ℤ) ∣ S-Q) (lift : Next P S n m b)
    (unit : IsCoprime (m:ℤ) b) (no : ¬Matches n m (earlier f n) b) :
    ∃ p : ℕ, LayerPrimitive.Prime p ∧ ¬p ∣ m ∧ p ∣ payload P S n ∧
      OddAt p (U P S n).natAbs := by
  have h := obstruction hp hs hn hit s sm lift no
  obtain ⟨p,k,pr,disc,first,a,d⟩ := h
  obtain ⟨z,e⟩ := lift
  let w := b + (m:ℤ)*z
  have u : U P S n = w * (m:ℤ)^2 := by unfold w; linear_combination e
  have cp := unit.add_mul_right_right z
  have pk := (intpow (p:=p)).mpr a
  have pu := dvd_trans (dvd_pow_self _ (by omega : 2*k+1≠0)) pk
  refine ⟨p,pr,?_,mem_payload hs (by omega) pr disc first (cast_dvd.mp pu),
    exact_odd pr (r:=k) pk (mt intpow.mp d)⟩
  intro pm
  have nw : ¬ p ∣ w.natAbs := by
    intro bad
    have v : IsCoprime (m:ℤ) w := by
      unfold w
      rw [mul_comm]
      exact cp
    have t := Int.isCoprime_iff_nat_coprime.mp v
    rw [Int.natAbs_natCast] at t
    exact pr.1.ne' (Nat.eq_one_of_dvd_one (by rw [← t.gcd_eq_one];exact Nat.dvd_gcd pm bad))
  rw [u,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at pk
  rw [u] at d
  have dd := mt (intpow (p:=p)).mp d
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at dd
  exact odd_nonsquare pr (exact_odd pr (r:=k) ((pr.cancel nw _).mp pk)
    (mt (pr.cancel nw _).mpr dd)) ⟨m,sq _⟩

/-- The admissible points of one entire progression pass the square lift
at m but are excluded by the following digit. -/
theorem progression (hp : Admissible P Q) (hn : 30<n)
    (hit : m ∣ payload P Q n) (s : Signed P Q f)
    (unit : IsCoprime (m:ℤ) b) (no : ¬Matches n m (earlier f n) b)
    (B : ℤ) : ∃ R : ℤ, B<R ∧ Admissible P R ∧ (m:ℤ) ∣ R-Q ∧
      ∀ S : ℤ, Admissible P S → (m:ℤ)^3 ∣ S-R →
        Next P S n m b ∧ m^2 ∣ payload P S n ∧
        ∃ p : ℕ, LayerPrimitive.Prime p ∧ ¬p ∣ m ∧ p ∣ payload P S n ∧
          OddAt p (U P S n).natAbs := by
  have h12 : 12<n := by omega
  obtain ⟨R,l,a,d,z,e⟩ := prescribe hp h12 hit
    ((first_coprime hp h12 hit).pow_right (n:=2)) (sq_pos_of_ne_zero hp.1)
    (dvd_pow_self P (by decide : 2 ≠ 0)) 2 ((m:ℤ)*b) B
  have r := dvd_trans (dvd_mul_right _ _) d
  refine ⟨R,l,a,r,?_⟩
  intro S hs step
  have t : (m:ℤ)^3 ∣ U P S n - U P R n := by
    rw [← Nat.cast_pow] at step ⊢
    exact congr_Q P R S step n
  have sm : (m:ℤ) ∣ S-Q := by
    simpa using dvd_add (dvd_trans (dvd_pow_self _ (by decide : 3≠0)) step) r
  have lift : Next P S n m b := by
    obtain ⟨k,hk⟩ := t
    refine ⟨k+z,?_⟩
    linear_combination hk+e
  refine ⟨lift,power_back hs h12 (keep_all hp hs h12 hit sm) ?_,
    outside hp hs hn hit s sm lift unit no⟩
  simpa using dvd_add (dvd_trans (pow_dvd_pow (m:ℤ) (show 2≤3 by decide)) lift)
    (dvd_mul_right ((m:ℤ)^2) b)

#print axioms four
#print axioms outside
#print axioms progression
end Granville.Digit30
