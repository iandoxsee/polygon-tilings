import PairedRows
import GeneralPowers
import SignFactor

/-! An interface between arithmetic splittings and the two cutoff proofs.
The tested order n can differ from the original Lucas index.
Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace FirstPrimes.PairModel
open LatticeRoots LatticeTrace SplitFamilies FiniteTwo LatticeRows
variable {D₀ n : ℕ} {dbl δ : Bool}

def Model (n D₀ : ℕ) (dbl δ : Bool) : Prop :=
  ∀ {F A R : Type} [CommRing F] [CommRing A] [CommRing R]
    [IsDomain F] [IsDomain A] [CharZero A] [CharP R 2]
    (E : Extension F A) {p : PowerBasis ℤ F} (D : LatticeReal.Places p)
    (π : A →+* R),
    Function.Involutive E.bar →
    (∀ x, E.bar x = x ↔ ∃ w, E.i w = x) →
    (∀ j, ∃ τ : A →+* ℂ, ∀ x, τ (E.i x) = (D.σ j x : ℂ)) →
    ∀ {S t : A} {e M : ℕ}, IsPrimitiveRoot S (2*e) → IsPrimitiveRoot t M →
    E.bar S*S=1 → E.bar t*t=1 → Odd M → D₀ ∣ M → 0<e → 4 ∣ e →
    ∀ N : ℕ, ∃ (w r : F) (c : A), w^2 = 1+2*r ∧ Compatible E D w c n ∧
      ∀ l j, π (E.i w*c*Z S t M N l j) =
        X (π S) (π t) M N e dbl δ l j

def Beyond (D₀ : ℕ) (dbl : Bool) (n : ℕ) : Prop :=
  ((D₀=1 ∨ D₀=3) ∧ firstIndex dbl ≤ n) ∨
  GeneralFamilies.cutoff D₀ ≤ n ∨
  ∃ r : ℕ, 0 < r ∧ CyclicPowers.threshold r D₀ ≤ n^r

theorem large (od : Odd D₀) (lo : Beyond D₀ dbl n) : 3 < n := by
  rcases lo with ⟨_,lo⟩|lo|⟨r,hr,lo⟩
  · exact lt_of_lt_of_le (by cases dbl <;> decide : 3 < firstIndex dbl) lo
  · exact lt_of_lt_of_le (GeneralFamilies.lower od) lo
  · exact GeneralPowers.lower od hr lo

open CycloFixed
variable {a N M : ℕ}
set_option maxHeartbeats 2000000 in
theorem rows (on : Odd N) (om : Odd M) (hm' : 1 < M) (dn : N ∣ M) (dd : D₀ ∣ M)
    (model : Model (2^a*N) D₀ dbl δ) :
    (∃ z : CyclicPackage.K, IsPrimitiveRoot z M) ∧
    CyclicExtraction.Data CyclicPackage.K M N a dbl δ := by
  have hm : 3 < 2 * max 4 (2^a) * M :=
    lt_of_lt_of_le (by omega : 3 < 2 * max 4 (2^a)) (Nat.le_mul_of_pos_right _ om.pos)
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
  obtain ⟨w,r,c,odd,pair,row⟩ := model E (real hm) U.π (inv hm) (fixed hm)
    (fun j => ⟨full hm j, extend hm j⟩) ps pt is' it om dd (by omega) he N
  exact ⟨root,paired_rows E (real hm) U on om hm' dn (fixed hm)
    ps pt is' it rs G stable β bridge linv comm realI odd pair row⟩

theorem impossible (od : Odd D₀) (sf : Squarefree D₀) (lo : Beyond D₀ dbl n) :
    ¬ Model n D₀ dbl δ := by
  intro model
  have hn := large od lo
  obtain ⟨a,N,on,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  letI : NeZero N := ⟨on.pos.ne'⟩
  rcases lo with ⟨hd,lo⟩|lo
  · obtain ⟨om,hm,dn,dd⟩ := conductor_facts on hd
    obtain ⟨root,h⟩ := rows on om hm dn dd model
    exact CyclicExtraction.impossible on hd lo root h
  obtain ⟨M,D,d,cp,om,hm,dn,dd,ml,ms⟩ := GeneralData.levels on od sf
  obtain ⟨root,h⟩ := rows on om hm dn dd model
  rcases lo with lo|⟨r,hr,lo⟩
  · exact CyclicCubic.impossible on od.pos d cp (od.of_dvd_nat d) (sf.squarefree_of_dvd d)
      om hm ml ms lo root h
  · exact CyclicPowers.impossible on od.pos d cp (od.of_dvd_nat d) (sf.squarefree_of_dvd d)
      om hm ml ms hr lo root h

#print axioms rows
#print axioms impossible
end FirstPrimes.PairModel
