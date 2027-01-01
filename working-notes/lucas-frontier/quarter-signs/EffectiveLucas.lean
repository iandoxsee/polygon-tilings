import Discard
import ExplicitScale

noncomputable section
namespace Granville
open Real NumberField LucasContact BoxSplit
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded

variable {F : Type} [Field F] [NumberField F] {P Q : ℤ}
variable {n m k : ℕ} {L : List ℕ}

lemma reordered (x : F) : radical ![x,-1,-(1-x)] = rad x := by
  rw [← triple_rad, radical_eq_mean, radical_eq_mean]
  congr 1
  funext v
  classical
  unfold localRad
  have one (a b c : F) :
      (∀ i j : Fin 3, v.abv (![a,b,c] i) = v.abv (![a,b,c] j)) ↔
      v.abv a = v.abv b ∧ v.abv c = v.abv b := by
    constructor
    · intro h; exact ⟨h 0 1,h 2 1⟩
    · rintro ⟨h1,h2⟩
      have all (i : Fin 3) : v.abv (![a,b,c] i) = v.abv b := by
        fin_cases i
        · exact h1
        · rfl
        · exact h2
      exact fun i j => (all i).trans (all j).symm
  split <;> split <;> first | rfl | (exfalso; simp only [one, AbsoluteValue.map_neg] at *; grind)

namespace FieldData
variable (a : FieldData P Q m F)

def twisted (k : ℕ) : Fin 3 → F :=
  ![(a.a : F)^k, -(a.z * (a.b : F)^k), (a.a : F)^k - a.z * (a.b : F)^k]

lemma twisted_balance (hp : Admissible P Q) (hm : 0 < m) (v : InfinitePlace F) :
    max (v (a.twisted k 0)) (v (a.twisted k 1)) = exp (k * ht a.g) := by
  have h := congrArg v a.zpow
  rw [map_pow, map_one] at h
  have hz := (pow_left_inj₀ (apply_nonneg v _) zero_le_one hm.ne').mp (h.trans (one_pow _).symm)
  change max (v ((a.a : F)^k)) (v (-(a.z * (a.b : F)^k))) = _
  have neg : v (-(a.z * (a.b:F)^k)) = v (a.z * (a.b:F)^k) := v.val.map_neg _
  rw [neg, map_mul, hz, one_mul, map_pow, map_pow, exp_nat_mul, ← a.M_eq hp v]
  rcases le_total (v (a.a:F)) (v (a.b:F)) with u|u
  · rw [max_eq_right u, max_eq_right (pow_le_pow_left₀ (apply_nonneg _ _) u _)]
  · rw [max_eq_left u, max_eq_left (pow_le_pow_left₀ (apply_nonneg _ _) u _)]

lemma twisted_facts (hp : Admissible P Q) (hm : 0 < m) (hk : 0 < k) :
    (∀ j, a.twisted k j ≠ 0) ∧ radical (a.twisted k) = rad (a.g^k/a.z) := by
  have hb := right_ne_zero_of_mul
    (a.prod ▸ (show (Q:F) ≠ 0 by exact_mod_cast hp.2.1) : (a.a:F)*(a.b:F) ≠ 0)
  let x := a.g^k / a.z
  let t := a.z * (a.b:F)^k
  have ht : t ≠ 0 := mul_ne_zero (a.znz hm) (pow_ne_zero _ hb)
  have hx : t * x = (a.a:F)^k := by
    unfold t x
    rw [a.ratio, mul_pow]
    field_simp [a.znz hm]
  have eq : a.twisted k = t • ![x,-1,-(1-x)] := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [twisted, mul_sub, hx, t]
  rw [eq, radical_smul _ ht, reordered]
  refine ⟨fun j => ?_,rfl⟩
  rw [Pi.smul_apply, smul_eq_mul]
  refine mul_ne_zero ht ?_
  fin_cases j
  · exact div_ne_zero (pow_ne_zero k a.gne) (a.znz hm)
  · exact neg_ne_zero.mpr one_ne_zero
  · exact neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm (a.nz hm hk)))

/-- Uses the previously verified order and multiplicity sieve. The three
    real inequalities are the quantitative requirements on the index split. -/
theorem effectiveLucas (hp : Admissible P Q) (hn : 3 < n)
    (large : horizon (digits (2^5800)) ≤ n) (s : Parts n m k L)
    (length : 0.99 * log n ≤ log ((k:ℝ)/3))
    (old : (((L.map (fun p => k/p)).sum : ℕ) : ℝ) + 6 ≤ 0.02*k)
    (loss : 2*log (2*n:ℝ) + (L.length+3:ℝ)*log 2 ≤ (k:ℝ)/300)
    (build : ∀ p : Setup, p.H = k * ht a.g → p.s = 2^5800 →
      p.k = digits (2^5800) → p.eps = 1/100 →
      ∃ c : p.par.Code, Nonempty (Inputs p c (a.twisted k) (localRad (a.twisted k)))) :
    NewPrime P Q n := by
  have hk : (0:ℝ) < k := by exact_mod_cast s.posK
  have hu := mul_le_mul_of_nonneg_left a.hsmall hk.le
  have z : (k:ℝ)/3 ≤ k * ht a.g := by linarith
  have pos : 0 < ht a.g := by linarith [a.hsmall]
  have split := length.trans (log_le_log (by positivity) z)
  obtain ⟨nz, rad⟩ := a.twisted_facts hp s.posM s.posK
  have add : a.twisted k 0 + a.twisted k 1 = a.twisted k 2 := by
    exact (sub_eq_add_neg _ _).symm
  apply new_prime hn
  by_contra bad
  have low := noLowRadical large split (mul_pos hk pos) (a.twisted k) add nz
    (a.twisted_balance hp s.posM) build
  rw [rad] at low
  have raw := a.raw_rad hp s bad
  linarith only [raw, low, loss, z, hk, mul_le_mul_of_nonneg_right old pos.le]

#print axioms effectiveLucas
end FieldData
end Granville
