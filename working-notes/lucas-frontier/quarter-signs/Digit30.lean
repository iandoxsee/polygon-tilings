import Inherited30
import Prescribe29

namespace Granville.Digit30
open Audit28 Audit27 LayerPrimitive OldBound Finset ExceptionAudit Permutation29

variable {P Q S b : ℤ} {n m : ℕ} {f h : ℕ → ℤ}

def Allowed (n : ℕ) (c : ℤ) := c.natAbs = 1 ∨ LucasTwist.Candidate n c.natAbs

lemma small_set (hp : Admissible P Q) (hn : 12<n) :
    let g := Nat.gcd n (last P Q n)
    g = 1 ∨ LucasTwist.Candidate n g := by
  intro g
  have hn0 : 0<n := by omega
  have nz := hp.2.2.2.2 n hn0
  obtain ⟨A,C,la,e⟩ := actual P Q hn0 nz
  have gn : g ∣ n := Nat.gcd_dvd_left ..
  have ga : g ∣ A.natAbs := by rw [e]; exact Nat.gcd_dvd_right ..
  have gp := Nat.pos_of_dvd_of_pos gn hn0
  have can (p : ℕ) (pr : LayerPrimitive.Prime p) (d : p ∣ g) :=
    candidate (admissibleCp hp) hn0 nz la pr (dvd_trans d ga) (dvd_trans d gn)
  by_cases z : g=1
  · exact Or.inl z
  obtain ⟨p,r,d⟩ := prime_factor (show 1<g by omega)
  have cp := can p r d
  obtain ⟨w,ew⟩ := d
  have posw : 0<w := Nat.pos_of_dvd_of_pos ⟨p,ew.trans (mul_comm _ _)⟩ gp
  by_cases l : w=1
  · rw [l,mul_one] at ew
    exact Or.inr (ew.symm ▸ cp)
  obtain ⟨q,s,dq⟩ := prime_factor (show 1<w by omega)
  have pq := LucasTwist.unique hn cp (can q s (dvd_trans dq ⟨p,ew.trans (mul_comm _ _)⟩))
  subst q
  exfalso
  apply simple_index hp hn la r cp.2.1
  apply dvd_trans _ ga
  rw [ew,sq]
  exact Nat.mul_dvd_mul_left _ dq

/-- Signed index correction. No hypothesis on the factorization of n. -/
lemma corrected (hp : Admissible P Q) (hn : 12<n) (s : Signed P Q f) :
    ∃ c : ℤ, Allowed n c ∧ f n = c * payload P Q n := by
  let g := Nat.gcd n (last P Q n)
  have eq : (f n).natAbs = g * payload P Q n :=
    (magnitude hp (by omega) s).trans (Audit27.split n _)
  have gn : Allowed n (g:ℤ) := by unfold Allowed; rw [Int.natAbs_natCast]; exact small_set hp hn
  have u : |f n| = (g:ℤ)*payload P Q n := by
    rw [← Int.natCast_natAbs,eq,Nat.cast_mul]
  rcases le_total 0 (f n) with l|l
  · exact ⟨g,gn,by rwa [abs_of_nonneg l] at u⟩
  exact ⟨-(g:ℤ),by simpa [Allowed] using gn,by rw [abs_of_nonpos l] at u;linear_combination -u⟩

def Matches (n m : ℕ) (O b : ℤ) : Prop :=
  ∃ c y : ℤ, Allowed n c ∧ (m:ℤ) ∣ b-O*c*y^2

def Next (P S : ℤ) (n m : ℕ) (b : ℤ) : Prop :=
  (m:ℤ)^3 ∣ U P S n - (m:ℤ)^2*b

lemma power_back (hp : Admissible P Q) (hn : 12<n) (hit : m ∣ payload P Q n)
    (d : (m:ℤ)^2 ∣ U P Q n) : m^2 ∣ payload P Q n := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k pp pk
  by_cases z : k=0
  · simp [z]
  have pm := pp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p z) pk)
  apply ((prime_profile hp hn (Nat.prime_def.mp pp) (dvd_trans pm hit)).1 k).mpr
  exact dvd_trans pk (intpow.mpr d)

lemma keep_all (hp : Admissible P Q) (hs : Admissible P S) (hn : 12<n)
    (hit : m ∣ payload P Q n) (sm : (m:ℤ) ∣ S-Q) : m ∣ payload P S n := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k pp pk
  by_cases z : k=0
  · simp [z]
  have pm := dvd_trans (dvd_pow_self p z) pk
  have pr := Nat.prime_def.mp pp
  have ph := (keep hp hs hn pr (dvd_trans (Int.natCast_dvd_natCast.mpr pm) sm)).mpr
    (dvd_trans pm hit)
  apply ((prime_profile hs hn pr ph).1 k).mpr
  have u := cast_dvd.mp (dvd_trans hit (payload_div (by omega)))
  have v : (m:ℤ) ∣ U P S n := by simpa using dvd_add (congr_Q P Q S sm n) u
  exact dvd_trans pk (cast_dvd.mpr v)

/-- A square on the remaining support forces the next digit to lie
in a common signed square class across all marked primes. -/
theorem next_class (hp : Admissible P Q) (hs : Admissible P S) (hn : 30<n)
    (hit : m ∣ payload P Q n) (s : Signed P Q f)
    (sm : (m:ℤ) ∣ S-Q) (lift : Next P S n m b)
    (bad : ¬HasWitness P S n) : Matches n m (earlier f n) b := by
  have h12 : 12<n := by omega
  have nz : (m:ℤ) ≠ 0 := by exact_mod_cast (pos hp h12 hit).ne'
  have d : (m:ℤ)^2 ∣ U P S n := by
    simpa using dvd_add (dvd_trans (pow_dvd_pow (m:ℤ) (show 2≤3 by decide)) lift)
      (dvd_mul_right ((m:ℤ)^2) b)
  have a := power_back hs h12 (keep_all hp hs h12 hit sm) d
  have sqr : Square (payload P S n) := by
    by_contra no
    exact bad ((clean_iff hs h12).mpr no)
  obtain ⟨w,e⟩ := sqr
  rw [← sq] at e
  rw [e] at a
  obtain ⟨y,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp a
  obtain ⟨h,t⟩ := signed_exists hs hn
  obtain ⟨c,cn,ch⟩ := corrected hs h12 t
  refine ⟨c,y,cn,?_⟩
  have tr := transport hp h12 hit s t sm
  obtain ⟨u,hu⟩ := tr
  obtain ⟨v,hv⟩ := lift
  rw [split_signed t (by omega),ch,e,Nat.cast_pow,Nat.cast_mul] at hv
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 nz)).mp
  refine ⟨c*(y:ℤ)^2*u-v,?_⟩
  linear_combination (m:ℤ)^2*c*(y:ℤ)^2*hu - hv

theorem obstruction (hp : Admissible P Q) (hs : Admissible P S) (hn : 30<n)
    (hit : m ∣ payload P Q n) (s : Signed P Q f)
    (sm : (m:ℤ) ∣ S-Q) (lift : Next P S n m b)
    (no : ¬Matches n m (earlier f n) b) : HasWitness P S n := by
  by_contra bad
  exact no (next_class hp hs hn hit s sm lift bad)

#print axioms corrected
#print axioms power_back
#print axioms keep_all
#print axioms next_class
#print axioms obstruction
end Granville.Digit30
