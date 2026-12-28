import FirstPrimes.MobiusParity
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic

/-! Derive the affine input of §4 from the one-level parity formula. -/
namespace FirstPrimes.ReducedOrder
open FirstPrimes.MobiusParity

def R (k m : ℕ) := k / k.gcd m

theorem test {k : ℕ} (hk : 0 < k) (m t : ℕ) :
    R k m ∣ t ↔ k ∣ t*m := by
  have hg := Nat.gcd_pos_of_pos_left m hk
  have hm := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)
  have aux : k ∣ t*m ↔ R k m ∣ t*(m/k.gcd m) := by
    conv_rhs =>
      rw [← Nat.mul_dvd_mul_iff_left hg, mul_left_comm,
        show k.gcd m * R k m = k from he,hm]
  rw [aux]
  exact ⟨(dvd_mul_of_dvd_left · _),(Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right⟩

theorem strip {k : ℕ} (hk : 0 < k) (m p : ℕ) (hp : p.Prime) :
    R k m = (if p ∣ R k m then p else 1) * R k (p*m) := by
  have aux (t : ℕ) : R k (p*m) ∣ t ↔ R k m ∣ p*t := by
    rw [test hk,test hk,mul_left_comm, mul_assoc]
  split
  next h =>
    apply Nat.dvd_antisymm
    · exact (aux _).mp dvd_rfl
    · rw [← Nat.dvd_div_iff_mul_dvd h,aux,Nat.mul_div_cancel' h]
  next h =>
    rw [one_mul]
    apply Nat.dvd_antisymm
    · exact (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left ((aux _).mp dvd_rfl)
    · exact (aux _).mpr (dvd_mul_left _ _)

def eps (n : ℕ) : ℤ := if n%8 = 3 ∨ n%8 = 5 then 1 else 0

theorem eps_mul {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    2 ∣ eps (m*n) - eps m - eps n := by
  obtain ⟨u,hu⟩ := hm
  obtain ⟨v,hv⟩ := hn
  have a : m%8=1 ∨ m%8=3 ∨ m%8=5 ∨ m%8=7 := by omega
  have b : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
  unfold eps
  rw [Nat.mul_mod]
  rcases a with ha|ha|ha|ha <;> rcases b with hb|hb|hb|hb <;> rw [ha,hb] <;> decide

theorem stable {k : ℕ} (hk : 0 < k) (m p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (ne : q ≠ p) : q ∣ R k (p*m) ↔ q ∣ R k m := by
  have h : ¬q ∣ p := fun h => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  rw [strip hk m p hp,hq.dvd_mul]
  split <;> simp [h,hq.not_dvd_one]

def slope (k m : ℕ) (p : ℤ) := if p.natAbs ∣ R k m then eps p.natAbs else 0

theorem change_bit {k : ℕ} (hk : 0 < k) (odd : Odd k) (m p : ℕ)
    (hp : p.Prime) (po : Odd p) :
    2 ∣ eps (R k (p*m)) - (eps (R k m) + slope k m p) := by
  have oh : Odd (R k (p*m)) :=
    Odd.of_dvd_nat odd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have eq := strip hk m p hp
  unfold slope
  rw [Int.natAbs_natCast]
  split
  next h =>
    rw [if_pos h] at eq
    have h' := eps_mul po oh
    rw [eq]
    omega
  next h =>
    rw [if_neg h,one_mul] at eq
    rw [eq]
    simp

theorem affine {k m : ℕ} (hk : 0 < k) (odd : Odd k) {ps : List ℕ}
    (hp : ∀ p ∈ ps, p.Prime ∧ Odd p) (nd : ps.Nodup)
    {f a : ℤ → ℤ} {x b : ℤ}
    (ha : ∀ p ∈ ps, a p = slope k (x.natAbs*m) p)
    (hb : 2 ∣ eps (R k (x.natAbs*m)) - b)
    (vals : OnCube (fun z => 2 ∣ f z - eps (R k (z.natAbs*m))) (ps.map Nat.cast) x) :
    Fits f a (ps.map Nat.cast) x b := by
  induction ps generalizing x b with
  | nil =>
    change 2 ∣ f x - eps (R k (x.natAbs*m)) at vals
    obtain ⟨t,ht⟩ : (2:ℤ) ∣ f x - b := by omega
    exact ⟨t,by omega⟩
  | cons p ps ih =>
    obtain ⟨pr,po⟩ := hp p (by simp)
    obtain ⟨ne,nn⟩ := List.nodup_cons.mp nd
    have ht : ∀ q ∈ ps, Nat.Prime q ∧ Odd q := fun q hq => hp q (by simp [hq])
    simp only [List.map_cons,OnCube] at vals
    rw [List.map_cons,Fits]
    have io : Odd (p : ℤ) := by exact_mod_cast po
    refine ⟨io,ih ht nn (fun q hq => ha q (by simp [hq])) hb vals.1,
      ih ht nn ?_ ?_ vals.2⟩
    · intro q hq
      have hne : q ≠ p := by rintro rfl; contradiction
      rw [ha q (by simp [hq]),Int.natAbs_mul,Int.natAbs_natCast,mul_assoc]
      simp only [slope,Int.natAbs_natCast,stable hk _ p q pr (ht q hq).1 hne]
    · rw [ha p (by simp),Int.natAbs_mul,Int.natAbs_natCast,mul_assoc]
      have h := change_bit hk odd (x.natAbs*m) p pr po
      omega

/-- The slopes at m and 3m agree in the two regimes where the
manuscript needs them. A single factor of three is deliberately absent. -/
theorem same_three {k m : ℕ} (hk : 0 < k)
    (regime : ¬ 3 ∣ k ∨ (9 ∣ k ∧ ¬ 3 ∣ m)) (q : ℕ) (hq : q.Prime) :
    slope k (3*m) q = slope k m q := by
  have h3 : Nat.Prime 3 := by decide
  have iff : q ∣ R k (3*m) ↔ q ∣ R k m := by
    by_cases hne : q = 3
    · subst q
      have sub (a : ℕ) : R k a ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      rcases regime with no|⟨h9,no⟩
      · exact iff_of_false (fun h => no (dvd_trans h (sub _))) (fun h => no (dvd_trans h (sub _)))
      have hv : 9 ∣ R k (3*m)*(3*m) := dvd_trans h9 ((test hk _ _).mp dvd_rfl)
      rw [mul_left_comm] at hv
      have ht := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
        (show 3*3 ∣ 3 * (R k (3*m)*m) from hv)
      have hd := (h3.dvd_mul.mp ht).resolve_right no
      have he := strip hk m 3 h3
      exact iff_of_true hd (he.symm ▸ dvd_mul_of_dvd_right hd _)
    · exact stable hk m 3 q h3 hq hne
  simp only [slope, Int.natAbs_natCast, iff]

theorem reduce {k z v : ℕ} (hz : 0 < z) (hv : 0 < v) (eq : k = z*v) (m : ℕ) :
    R k (z*m) = R v m := by
  have aux (t : ℕ) : R k (z*m) ∣ t ↔ R v m ∣ t := by
    rw [test (by rw [eq];exact mul_pos hz hv),test hv,eq,mul_left_comm t,
      Nat.mul_dvd_mul_iff_left hz]
  exact Nat.dvd_antisymm ((aux _).mpr dvd_rfl) ((aux _).mp dvd_rfl)

theorem move_order {p L : ℕ} {c d t : ℤ} (pp : 0 < p) (pl : 0 < L)
    (hu : IsUnit (p : ZMod L)) (ht : (p : ZMod L)*t = c) :
    R (p*L) (c*(p*d)).natAbs = R (p*L) (p*t*d).natAbs := by
  have aux (z : ℕ) (a : ℤ) :
      R (p*L) (p*a).natAbs ∣ z ↔ (z : ZMod L)*a = 0 := by
    rw [test (mul_pos pp pl),Int.natAbs_mul,Int.natAbs_natCast,mul_left_comm z,
      Nat.mul_dvd_mul_iff_left pp,← Int.natAbs_natCast z, ← Int.natAbs_mul,
      ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_natCast,Int.natAbs_natCast]
  rw [show c*(p*d) = (p:ℤ)*(c*d) by ring,mul_assoc (p:ℤ) t d]
  have e (z : ℕ) : R (p*L) (p*(c*d)).natAbs ∣ z ↔ R (p*L) (p*(t*d)).natAbs ∣ z := by
    rw [aux,aux,Int.cast_mul,Int.cast_mul,← ht,mul_assoc (p : ZMod L),
      mul_left_comm (z : ZMod L), hu.mul_right_eq_zero]
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

end FirstPrimes.ReducedOrder
