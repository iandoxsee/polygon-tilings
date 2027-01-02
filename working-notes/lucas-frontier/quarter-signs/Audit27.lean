import SquarefreeFrontier

namespace Granville.Audit27
open LayerPrimitive LucasTwist ExceptionAudit

variable {P Q A C : ℤ} {n p m : ℕ}

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

private theorem small2 : ∀ a b : ZMod 4, a^2-2*b=0 → 2*a=0 ∧ 2*b=0 := by decide +kernel
private theorem small3 : ∀ a b : ZMod 9, (a^3-3*a*b)^2-b^3=0 →
    3*a=0 ∧ 3*b=0 := by decide +kernel
private theorem small5 : ∀ a b : ZMod 25, a^4-3*a^2*b+b^2=0 →
    5*a=0 ∧ 5*b=0 := by decide +kernel

private lemma uncast {a : ℤ} (pr : LayerPrimitive.Prime p)
    (h : (p:ZMod (p^2))*a=0) : (p:ℤ) ∣ a := by
  have d : ((p^2:ℕ):ℤ) ∣ (p:ℤ)*a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_mul,Int.cast_natCast] using h
  rw [Nat.cast_pow,sq] at d
  have := pr.1
  exact (mul_dvd_mul_iff_left (by positivity : (p:ℤ) ≠ 0)).mp d

private lemma tiny (hp : Admissible P Q) (r : LayerPrimitive.Prime p)
    (low : p ≤ 3) : ¬ (p:ℤ)^2 ∣ U (V P Q p) (Q^p) p := by
  intro h
  have : p=2 ∨ p=3 := by have := r.1; omega
  have div : (p:ZMod (p^2))*P=0 ∧ (p:ZMod (p^2))*Q=0 := by
    have h0 : (↑(U (V P Q p) (Q^p) p):ZMod (p^2)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
      exact h
    rcases this with rfl|rfl
    · have e : U (V P Q 2) (Q^2) 2 = P^2-2*Q := by simp [V,U];ring
      rw [e] at h0
      push_cast at h0
      exact small2 P Q h0
    · have e : U (V P Q 3) (Q^3) 3 = (P^3-3*P*Q)^2-Q^3 := by simp [V,U];ring
      rw [e] at h0
      push_cast at h0
      exact small3 P Q h0
  exact admissibleCp hp p r (uncast r div.1) (uncast r div.2)

private lemma large (hp : Admissible P Q) (r : LayerPrimitive.Prime p)
    (big : 3 < p) : ¬ (p:ℤ)^2 ∣ U P Q p := by
  intro h
  by_cases h6 : 6 < p
  · have d : (p:ℤ) ∣ P^2-4*Q := by
      by_contra off
      have hit := dvd_trans (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)) h
      obtain ⟨k,pk,_,law⟩ := firstLaw r off (by omega : 0<p) hit
      rcases r.2 k ((law p).mp hit) with one|eq
      · have y := (law 1).mpr (one ▸ dvd_refl _)
        simp [U, ←cast_dvd,r.1.ne'] at y
      · subst k
        exact LucasRank.not_self r off hit fun j hj lt t =>
          Nat.not_dvd_of_pos_of_lt hj lt ((law j).mp t)
    exact (ramifiedOnce hp (Nat.prime_def.mpr r) h6 d).2 h
  have e5 : p=5 := by
    have ne4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ Nat.prime_def.mpr r)
    have ne6 : p ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ Nat.prime_def.mpr r)
    omega
  subst p
  have h0 : (↑(U P Q 5):ZMod (5^2))=0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
    exact h
  have e : U P Q 5 = P^4-3*P^2*Q+Q^2 := by simp [U];ring
  rw [e] at h0
  push_cast at h0
  have div := small5 P Q h0
  exact admissibleCp hp 5 r (uncast r div.1) (uncast r div.2)

open LucasSquareClass

/-- Index-prime contamination is simple even at nonsquarefree indices. -/
theorem simple_index (hp : Admissible P Q) (hn : 12 < n)
    (la : Layer P Q n A C) (r : LayerPrimitive.Prime p) (pn : p ∣ n) :
    ¬ p^2 ∣ A.natAbs := by
  intro h
  let m := n / p
  have eq : m*p=n := Nat.div_mul_cancel pn
  have pm : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) pn) (by have := r.1;omega)
  obtain ⟨k,ek⟩ := la.lower p r pn
  have u := (powerPair hp pm).2.1 p
  rw [eq,la.factor,ek,mul_left_comm] at u
  have eu := mul_left_cancel₀ (hp.2.2.2.2 _ pm) u
  have high : (p:ℤ)^2 ∣ U (V P Q m) (Q^m) p := by
    rw [← eu]
    exact dvd_mul_of_dvd_left (intpow.mp h) _
  by_cases big : 3 < p
  · exact large (powerPair hp pm).1 r big high
  have cand := candidate (admissibleCp hp) (by omega : 0<n)
    (hp.2.2.2.2 n (by omega)) la r (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) h) pn
  have d : p ∣ m := by
    by_contra no
    have low := cand.2.2 m ⟨p,eq.symm⟩ no
    have := Nat.mul_le_mul (show m ≤ 4 by omega) (show p ≤ 3 by omega)
    omega
  obtain ⟨j,ej⟩ := d
  have pos : 0 < j := Nat.pos_of_dvd_of_pos ⟨p,ej.trans (mul_comm _ _)⟩ pm
  rw [ej,mul_comm p j,Vmul hp pos (by have := r.1;omega),pow_mul] at high
  exact tiny (powerPair hp pos).1 r (by omega) high

def clean (n x : ℕ) := x / Nat.gcd n x

lemma split (n x : ℕ) : x = Nat.gcd n x * clean n x :=
  (Nat.mul_div_cancel' (Nat.gcd_dvd_right n x)).symm

theorem clean_off (hp : Admissible P Q) (hn : 12 < n) (la : Layer P Q n A C)
    (r : LayerPrimitive.Prime p) (hit : p ∣ clean n A.natAbs) : ¬ p ∣ n := by
  intro pn
  have d := dvd_trans hit (show clean n A.natAbs ∣ A.natAbs from
    ⟨_, (split n A.natAbs).trans (mul_comm _ _)⟩)
  have b := Nat.dvd_gcd pn d
  apply simple_index hp hn la r pn
  rw [sq,split n A.natAbs]
  exact Nat.mul_dvd_mul b hit

theorem clean_layer (hp : Admissible P Q) (hn : 12 < n) (la : Layer P Q n A C) :
    HasWitness P Q n ↔ ¬ Square (clean n A.natAbs) := by
  have pos : 0<n := by omega
  constructor
  · rintro ⟨p,i,r,hd,first,h1,h2⟩
    have hit : (p:ℤ) ∣ U P Q n := dvd_trans (dvd_pow_self _ (by omega : 2*i+1≠0)) h1
    obtain ⟨off,ev⟩ := to_layer pos la r hd first hit
    have free : ¬p ∣ Nat.gcd n A.natAbs := fun d => off (dvd_trans d (Nat.gcd_dvd_left _ _))
    have tr (j) : (p:ℤ)^j ∣ U P Q n ↔ p^j ∣ clean n A.natAbs := by
      rw [ev]
      conv_rhs => rw [← r.cancel free, ← split]
    exact odd_nonsquare r (exact_odd r (r:=i) ((tr _).mp h1) (mt (tr _).mpr h2))
  intro ns
  obtain ⟨p,r,o⟩ := nonsquare_odd ns
  have off := clean_off hp hn la r (odd_dvd o)
  have no : ¬p ∣ Nat.gcd n A.natAbs := fun d => off (dvd_trans d (Nat.gcd_dvd_left _ _))
  have original := odd_mul r o no
  rw [← split] at original
  by_contra fail
  exact off (failure_supported (admissibleCp hp) pos (hp.2.2.2.2 n pos) la fail p r original)

/-- One condition, independent of support, coefficients or squarefree flags. -/
theorem clean_iff (hp : Admissible P Q) (hn : 12 < n) :
    HasWitness P Q n ↔ ¬ Square (clean n (last P Q n)) := by
  obtain ⟨A,C,la,e⟩ := actual P Q (by omega : 0<n) (hp.2.2.2.2 n (by omega))
  rw [← e]
  exact clean_layer hp hn la

#print axioms simple_index
#print axioms clean_iff
end Granville.Audit27
