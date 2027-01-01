import OneSquare

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w : ℕ} {s : List ℕ}

def fourSigns (q : ℕ) : Finset ℤ := {1,-1,(q:ℤ),-(q:ℤ)}

def residueSquare (l : ℕ) (x : ℤ) : Prop := ∃ y : ZMod l, (x:ZMod l) = y^2

/-- For q above the squarefree support, all four tests may use different
primes. This includes a prime index, a return, or an arbitrary multiplier. -/
theorem movingNecessary (hp : Admissible P Q) (hw : 0<w)
    (support : ∀ j, Nat.Prime j → j ∣ w → j ∣ m)
    (sf : Squarefree m) (qr : Nat.Prime q) (q13 : 13≤q) (hi : m<q)
    (en : m=1*LucasCube.rad s) (cs : Complete m s) (nd : s.Nodup)
    (bad : ¬HasWitness P Q (w*m*q)) :
    ∃ t ∈ fourSigns q, ∃ y : ℤ, t * face P Q q w s = y^2 := by
  have mp : 0<m := Nat.pos_of_ne_zero sf.ne_zero
  have hn : 12<m*q := by nlinarith
  have cop := qr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mp hi)
  have both : Squarefree (m*q) := Nat.squarefree_mul_iff.mpr ⟨cop.symm,sf,qr.squarefree⟩
  have qp : LayerPrimitive.Prime q := Nat.prime_def.mp qr
  have cand : Candidate (m*q) q :=
    ⟨qp,dvd_mul_left _ _,LucasTwist.small mp rfl (by omega)
      (fun j hj d => (Nat.prime_dvd_prime_iff_eq (Nat.prime_def.mpr hj) qr).mp d)⟩
  have sub : ∀ j, Nat.Prime j → j ∣ w → j ∣ m*q :=
    fun j r d => dvd_mul_of_dvd_left (support j r d) _
  rw [mul_assoc, powerOdd hp hw (by omega : 1<m*q) sub] at bad
  obtain ⟨a,tc,_⟩ := uniqueAdjust (V P Q w) (Q^w) hn
  have sign : a=1 ∨ a=q := tc.elim (fun e => Or.inl e.1) (fun h => Or.inr (unique hn h.cand cand))
  have no : q ∉ s := fun h => Nat.not_dvd_of_pos_of_lt mp hi ((cs q).mp h).2
  have c : Complete (m*q) (q::s) := by
    intro j
    rw [List.mem_cons,cs]
    constructor
    · rintro (rfl|⟨p,d⟩)
      · exact ⟨qp,dvd_mul_left _ _⟩
      · exact ⟨p,dvd_mul_of_dvd_left d _⟩
    rintro ⟨p,d⟩
    exact (LayerPrimitive.Prime.split p d).elim (fun h => .inr ⟨p,h⟩)
      (fun h => .inl ((Nat.prime_dvd_prime_iff_eq (Nat.prime_def.mpr p) qr).mp h))
  have e : m*q = 1*LucasCube.rad (q::s) := by rw [en,LucasCube.rad,one_mul,one_mul,mul_comm]
  obtain ⟨y,h⟩ := (oneSquare (powerPair hp hw).1 hn both qr (by omega) e c
    (List.nodup_cons.mpr ⟨no,nd⟩) tc).mp bad
  have pos (j) (hj : j ∈ s) := Nat.zero_lt_of_lt ((cs j).mp hj).1.1
  rw [←sampleFace hp hw (by decide) pos, mul_one] at h
  unfold orient3 at h
  split at h
  · exact ⟨a,by rcases sign with rfl|rfl <;> simp [fourSigns],y,h⟩
  · exact ⟨-(a:ℤ),by rcases sign with rfl|rfl <;> simp [fourSigns],y,by rw [neg_mul,h]⟩

theorem movingWitness (hp : Admissible P Q) (hw : 0<w)
    (support : ∀ j, Nat.Prime j → j ∣ w → j ∣ m)
    (sf : Squarefree m) (qr : Nat.Prime q) (q13 : 13≤q) (hi : m<q)
    (en : m=1*LucasCube.rad s) (cs : Complete m s) (nd : s.Nodup)
    (test : ∀ t ∈ fourSigns q, ∃ l : ℕ, ¬residueSquare l (t * face P Q q w s)) :
    HasWitness P Q (w*m*q) := by
  by_contra bad
  obtain ⟨t,mem,y,h⟩ := movingNecessary hp hw support sf qr q13 hi en cs nd bad
  obtain ⟨l,f⟩ := test t mem
  exact f ⟨y,by rw [h,Int.cast_pow]⟩

#print axioms movingNecessary
#print axioms movingWitness
end Granville
