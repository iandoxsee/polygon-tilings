import SplitTest
import CyclicPackage
import CycloPlaces

/-! First divisors of odd valuation outside the discriminant for four
infinite families, without restrictions on the factorization of n.
Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace FirstPrimes.FourFamilies
open LatticeRoots SplitLucas SplitFamilies FiniteTwo CycloFixed TargetEquivalence
variable {P Q u : ℤ} {a N D₀ n : ℕ} {double : Bool}

set_option maxHeartbeats 1800000 in
theorem assemble [NeZero N] (on : Odd N) (hd : D₀ = 1 ∨ D₀ = 3)
    (lo : firstIndex double ≤ 2^a*N)
    (hu : Odd u) (shape : Q = parameter D₀ double u)
    (co : P.gcd Q = 1) (hp : 0 < P) (disc : 4*Q < P^2)
    (hm : 3 < 2 * max 4 (2^a) * conductor N D₀)
    (D : LatticeReal.Places (pf hm))
    (ext : ∀ j, ∃ τ : O (2 * max 4 (2^a) * conductor N D₀) →+* ℂ,
      ∀ x, τ (i hm x) = (D.σ j x : ℂ)) :
    Witness P Q (2^a*N) := by
  have q4 : 4 ∣ Q := by
    rw [shape, parameter, mul_assoc, mul_assoc]
    exact dvd_mul_right _ _
  have q0 : 0 ≤ Q := by rw [shape, parameter]; split <;> positivity
  have op := SplitReturn.odd_base (Int.isCoprime_iff_gcd_eq_one.mpr co) q4
  have pr : P = 1+2*(P/2) := by omega
  obtain ⟨om,hm',_,_⟩ := conductor_facts on hd
  letI : NeZero (conductor N D₀) := ⟨om.pos.ne'⟩
  letI : NeZero (max 4 (2^a)) := ⟨by omega⟩
  obtain ⟨he,b,pe⟩ := dyadic a
  have ib : bar hm (po hm).gen * (po hm).gen = 1 := by
    rw [po_gen,bar_z,← pow_succ,Nat.sub_add_cancel (by omega), (z_prim hm).pow_eq_one]
  have prim : IsPrimitiveRoot (po hm).gen (2 * max 4 (2^a) * conductor N D₀) := by
    rw [po_gen]; exact z_prim hm
  obtain ⟨C,U,β,s,t,G,fin,root,ps,pt,is',it,rs,bridge,stable,linv,comm,realI⟩ :=
    CyclicPackage.setup (po hm) (bar hm) ib (po_min hm) prim om hm' pe he
  letI := fin
  obtain ⟨η,_,hη⟩ := eta (bar hm) pt it om hm'
  let E := LatticeTrace.extOf (i hm) (inj hm) (bar hm) (inv hm) (fixed hm) η hη
  exact LatticeTrace.exclude E D U on hd lo root co hp disc q4 q0 pr (inv hm)
    (fixed hm) ext ps pt is' it rs G stable β bridge linv comm realI hu shape

theorem positive_case (hd : D₀=1 ∨ D₀=3) (hu : Odd u)
    (shape : Q = parameter D₀ double u) (co : P.gcd Q = 1)
    (hp : 0 < P) (disc : 4*Q < P^2) (lo : firstIndex double ≤ n) :
    Witness P Q n := by
  have big : 12 < n := lt_of_lt_of_le (by cases double <;> decide : 12 < firstIndex double) lo
  obtain ⟨a,N,on,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  letI : NeZero N := ⟨on.pos.ne'⟩
  have hm : 3 < 2 * max 4 (2^a) * conductor N D₀ := by
    have h := (conductor_facts on hd).2.1
    exact lt_of_lt_of_le (by omega : 3 < 2 * max 4 (2^a)) (Nat.le_mul_of_pos_right _ (by omega))
  exact assemble on hd lo hu shape co hp disc hm (real hm)
    (fun j => ⟨full hm j,extend hm j⟩)

theorem witness (hd : D₀=1 ∨ D₀=3) (hu : Odd u)
    (shape : Q = parameter D₀ double u) (co : P.gcd Q = 1)
    (disc : 4*Q < P^2) (lo : firstIndex double ≤ n) : Witness P Q n := by
  have nn : 0 ≤ Q := by rw [shape,parameter]; split <;> positivity
  rcases lt_trichotomy 0 P with h|h|h
  · exact positive_case hd hu shape co h disc lo
  · rw [← h] at disc
    norm_num at disc
    omega
  · obtain ⟨q,pr,dis,rank,odd⟩ := positive_case hd hu shape
      (P := -P) (by simpa using co) (neg_pos.mpr h) (by rwa [neg_sq]) lo
    rw [neg_sq] at dis
    refine ⟨q,pr,dis,fun j => ?_,?_⟩
    · simpa only [minus,reflect_abs] using rank j
    · simpa only [minus,reflect_abs] using odd


theorem four (hu : Odd u) (co : P.gcd (4*u^2) = 1)
    (disc : 4*(4*u^2) < P^2) (lo : 13 ≤ n) :
    Witness P (4*u^2) n :=
  witness (D₀ := 1) (double := false) (by decide) hu
    (by norm_num [parameter]) co disc lo

theorem eight (hu : Odd u) (co : P.gcd (8*u^2) = 1)
    (disc : 4*(8*u^2) < P^2) (lo : 25 ≤ n) :
    Witness P (8*u^2) n :=
  witness (D₀ := 1) (double := true) (by decide) hu
    (by norm_num [parameter]) co disc lo

theorem twelve (hu : Odd u) (co : P.gcd (12*u^2) = 1)
    (disc : 4*(12*u^2) < P^2) (lo : 13 ≤ n) :
    Witness P (12*u^2) n :=
  witness (D₀ := 3) (double := false) (by decide) hu
    (by norm_num [parameter]) co disc lo

theorem twentyFour (hu : Odd u) (co : P.gcd (24*u^2) = 1)
    (disc : 4*(24*u^2) < P^2) (lo : 25 ≤ n) :
    Witness P (24*u^2) n :=
  witness (D₀ := 3) (double := true) (by decide) hu
    (by norm_num [parameter]) co disc lo

#print axioms witness
#print axioms four
#print axioms eight
#print axioms twelve
#print axioms twentyFour
end FirstPrimes.FourFamilies
