import NeighborAxis
namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w : ℕ} {s : List ℕ}

def Locked (P Q : ℤ) (l p : ℕ) : Prop :=
  (l:ℤ) ∣ Q ∨ (l:ℤ) ∣ P^2-4*Q ∨ (l:ℤ) ∣ U P Q (p-1) ∨ (l:ℤ) ∣ U P Q (p+1)

lemma sampleLocked (hp : Admissible P Q) (hw : 0 < w) (pr : Nat.Prime l)
    (lock : Locked P Q l p) : Locked (V P Q w) (Q^w) l p := by
  by_cases d : (l:ℤ) ∣ P^2-4*Q
  · exact .inr (.inl (by rw [(powerPair hp hw).2.2]; exact dvd_mul_of_dvd_left d _))
  by_cases u : (l:ℤ) ∣ U P Q w
  · exact .inr (.inl (by rw [(powerPair hp hw).2.2]; exact dvd_mul_of_dvd_right (dvd_pow u (by decide : 2 ≠ 0)) _))
  have pass (i : ℕ) (v : (l:ℤ) ∣ U P Q i) : (l:ℤ) ∣ U (V P Q w) (Q^w) i := by
    by_cases hi : i = 0
    · simp [hi,U]
    have e := (powerPair hp (Nat.pos_of_ne_zero hi)).2.1 w
    rw [mul_comm i,(powerPair hp hw).2.1] at e
    have t := dvd_mul_of_dvd_left v (U (V P Q i) (Q^i) w)
    rw [← e] at t
    exact (LayerPrimitive.Prime.zsplit (Nat.prime_def.mp pr) t).resolve_left u
  rcases lock with h|h|h|h
  · exact .inl (dvd_pow h hw.ne')
  · contradiction
  · exact .inr (.inr (.inl (pass _ h)))
  · exact .inr (.inr (.inr (pass _ h)))

lemma zeroBase (eq : (Q:ZMod l) = 0) (j : ℕ) :
    (U P Q (j+1):ZMod l) = (P:ZMod l)^j := by
  induction j with
  | zero => simp [U]
  | succ j ih => rw [recU j,Int.cast_sub,Int.cast_mul,Int.cast_mul,eq,zero_mul,sub_zero,
      ih,pow_succ']

lemma lockedPair (hp : Admissible P Q) (qr : Nat.Prime q)
    (big : 2 < q) (po : p%2=1) (lock : Locked P Q l p) :
    ∃ z : ZMod l, (U P Q q:ZMod l) * (U (V P Q p) (Q^p) q:ZMod l) = z^2 := by
  obtain ⟨j,rfl⟩ := qr.odd_of_ne_two (by omega)
  obtain ⟨i,rfl⟩ : Odd p := Nat.odd_iff.mpr po
  by_cases hb : (l:ℤ) ∣ Q
  · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb
    have v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (dvd_pow hb (by omega : 2*i+1 ≠ 0))
    refine ⟨(P:ZMod l)^j*(V P Q (2*i+1):ZMod l)^j,?_⟩
    rw [zeroBase h,zeroBase v,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j]
  let c := (Q:ZMod l)^i
  have a : (V P Q (2*i+1):ZMod l)^2 = (P:ZMod l)^2*c^2 := by
    have e : (l:ℤ) ∣ (P^2-4*Q)*U P Q (2*i)*U P Q (2*i+2) := by
      rcases lock with d|d|d|d
      · contradiction
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
      · exact dvd_mul_of_dvd_right d _
    have f : V P Q (2*i+1)^2 - P^2*(Q^i)^2 =
        (P^2-4*Q)*U P Q (2*i)*U P Q (2*i+2) := by
      rw [← pow_mul,Nat.mul_comm i]
      have a := (powerPair hp (by omega : 0 < 2*i+1)).2.2
      rw [pow_succ Q] at a
      linear_combination a + (P^2-4*Q)*cassiniShift P Q (2*i)
    rw [← f] at e
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr e
    push_cast at h
    exact sub_eq_zero.mp h
  have b : ((Q^(2*i+1):ℤ):ZMod l) = (Q:ZMod l)*c^2 := by
    rw [Int.cast_pow,pow_succ',Nat.mul_comm 2 i,pow_mul]
  refine ⟨(U P Q (2*j+1):ZMod l)*c^j,?_⟩
  rw [oddScale _ a b j,← pow_mul c, mul_pow (U P Q (2*j+1):ZMod l),← pow_mul c j,
      Nat.mul_comm j,sq (U P Q (2*j+1):ZMod l),mul_assoc]

#print axioms lockedPair
end Granville
