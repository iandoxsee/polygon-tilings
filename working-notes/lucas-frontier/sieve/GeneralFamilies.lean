import TransferRows
import LatticeGauss
import CyclicPackage
import CycloPlaces
import GeneralData
import CyclicCubic

/-! Arbitrary positive Q with 4 ∣ Q and 16 ∤ Q. The conductor and square
root are constructed internally. Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace FirstPrimes.GeneralFamilies
open LatticeRoots SplitLucas SplitFamilies FiniteTwo CycloFixed TargetEquivalence
variable {P Q u : ℤ} {a N D₀ n M : ℕ} {double : Bool}

set_option maxHeartbeats 2000000 in
theorem rows (on : Odd N) (om : Odd M) (hm' : 1 < M) (dn : N ∣ M) (dd : D₀ ∣ M)
    (hn : 3 < 2^a*N) (hu : Odd u) (shape : Q = parameter D₀ double u)
    (co : P.gcd Q = 1) (hp : 0 < P) (disc : 4*Q < P^2)
    (fail : ¬Witness P Q (2^a*N)) :
    (∃ z : CyclicPackage.K, IsPrimitiveRoot z M) ∧
    CyclicExtraction.Data CyclicPackage.K M N a double (decide (D₀%4=3)) := by
  have hm : 3 < 2 * max 4 (2^a) * M :=
    lt_of_lt_of_le (by omega : 3 < 2 * max 4 (2^a)) (Nat.le_mul_of_pos_right _ om.pos)
  have q4 : 4 ∣ Q := by
    rw [shape, parameter, mul_assoc, mul_assoc]
    exact dvd_mul_right _ _
  have q0 : 0 ≤ Q := by rw [shape, parameter]; split <;> positivity
  have op := SplitReturn.odd_base (Int.isCoprime_iff_gcd_eq_one.mpr co) q4
  have pr : P = 1+2*(P/2) := by omega
  letI : NeZero M := ⟨om.pos.ne'⟩
  letI : NeZero (max 4 (2^a)) := ⟨by omega⟩
  obtain ⟨he,b,pe⟩ := dyadic a
  have ib : bar hm (po hm).gen * (po hm).gen = 1 := by
    rw [po_gen,bar_z,← pow_succ,Nat.sub_add_cancel (by omega), (z_prim hm).pow_eq_one]
  have prim : IsPrimitiveRoot (po hm).gen (2 * max 4 (2^a) * M) := by
    rw [po_gen]; exact z_prim hm
  obtain ⟨C,U,β,s,t,G,fin,root,ps,pt,is',it,rs,bridge,stable,linv,comm,realI⟩ :=
    CyclicPackage.setup (po hm) (bar hm) ib (po_min hm) prim om hm' pe he
  letI := fin
  obtain ⟨η,_,hη⟩ := eta (bar hm) pt it om hm'
  let E := LatticeTrace.extOf (i hm) (inj hm) (bar hm) (inv hm) (fixed hm) η hη
  obtain ⟨c,hc,fc,row⟩ := coefficient_general U.π (bar hm) ps pt is' it om dd
    (by omega) he hu double N
  rw [← shape] at hc
  exact ⟨root,LatticeTrace.transfer_rows E (real hm) U on om hm' dn hn co hp disc q4 q0 pr
    (inv hm) (fixed hm) (fun j => ⟨full hm j, extend hm j⟩) ps pt is' it rs G stable β
    bridge linv comm realI hc fc row fail⟩

#print axioms rows

def cutoff (D₀ : ℕ) := 12*D₀*(8*∑ d ∈ D₀.divisors, d)^3

theorem lower (od : Odd D₀) : 3 < cutoff D₀ := by
  have one : 1 ≤ ∑ j ∈ D₀.divisors, j :=
    Finset.single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr od.pos.ne')
  have h : 1 ≤ (8*∑ d ∈ D₀.divisors, d)^3 := Nat.one_le_pow _ _ (by omega)
  have := od.pos
  exact lt_of_lt_of_le (by omega : 3 < 12*D₀) (Nat.le_mul_of_pos_right _ h)

theorem positive_case (od : Odd D₀) (sf : Squarefree D₀) (hu : Odd u)
    (shape : Q = parameter D₀ double u) (co : P.gcd Q = 1)
    (hp : 0 < P) (disc : 4*Q < P^2) (lo : cutoff D₀ ≤ n) :
    Witness P Q n := by
  have hn := lt_of_lt_of_le (lower od) lo
  obtain ⟨a,N,on,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  letI : NeZero N := ⟨on.pos.ne'⟩
  obtain ⟨M,D,d,cp,om,hm,dn,dd,ml,ms⟩ := GeneralData.levels on od sf
  by_contra fail
  obtain ⟨root,h⟩ := rows on om hm dn dd hn hu shape co hp disc fail
  exact CyclicCubic.impossible on od.pos d cp (od.of_dvd_nat d) (sf.squarefree_of_dvd d)
    om hm ml ms lo root h

/-- The threshold depends on the odd squarefree part alone. -/
theorem uniform (od : Odd D₀) (sf : Squarefree D₀) (hu : Odd u)
    (shape : Q = parameter D₀ double u) (co : P.gcd Q = 1)
    (disc : 4*Q < P^2) (lo : cutoff D₀ ≤ n) : Witness P Q n := by
  have nn : 0 ≤ Q := by rw [shape,parameter]; split <;> positivity
  rcases lt_trichotomy 0 P with h|h|h
  · exact positive_case od sf hu shape co h disc lo
  · rw [← h] at disc
    norm_num at disc
    omega
  · obtain ⟨q,pr,dis,rank,odd⟩ := positive_case od sf hu shape
      (P := -P) (by simpa using co) (neg_pos.mpr h) (by rwa [neg_sq]) lo
    rw [neg_sq] at dis
    refine ⟨q,pr,dis,fun j => ?_,?_⟩
    · simpa only [minus,reflect_abs] using rank j
    · simpa only [minus,reflect_abs] using odd

/-- In particular one threshold works for all first coefficients P,
chosen only after Q and the threshold. -/
theorem eventual (pos : 0 < Q) (four : 4 ∣ Q) (sixteen : ¬ 16 ∣ Q) :
    ∃ N : ℕ, ∀ P : ℤ, P.gcd Q = 1 → 4*Q < P^2 →
      ∀ n : ℕ, N ≤ n → ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ ℓ ∣ (P^2-4*Q).natAbs ∧
        (∀ j : ℕ, ℓ ∣ (W P Q j).natAbs ↔ n ∣ j) ∧
        Odd ((W P Q n).natAbs.factorization ℓ) := by
  obtain ⟨D₀,dbl,u,hu,od,sf,_,shape⟩ := GeneralData.shape pos four sixteen
  exact ⟨cutoff D₀,fun _ co disc _ lo => uniform od sf hu shape co disc lo⟩

#print axioms uniform
#print axioms eventual
end FirstPrimes.GeneralFamilies
