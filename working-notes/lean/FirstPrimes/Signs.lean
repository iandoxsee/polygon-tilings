import FirstPrimes.RealPlace
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-! Exact real sign certificate for the first 19 iterates of t ↦ 2 − t². -/
namespace FirstPrimes.Signs
open FirstPrimes.Index25 (F)
noncomputable section

private def scale : ℤ := 100000000000000

private def lo : ℕ → ℤ
  | 0 => 198422940262895
  | 1 => -193716632225728
  | 2 => -175261336008780
  | 3 => -107165358995825
  | 4 => 85155858312959
  | 5 => 127484797949571
  | 6 => 37476262916902
  | 7 => 185955297177330
  | 8 => -145793725484962
  | 9 => -12558103907845
  | 10 => 198422940262397
  | 11 => -193716632229193
  | 12 => -175261336022205
  | 13 => -107165359042883
  | 14 => 85155858212099
  | 15 => 127484797851612
  | 16 => 37476262478925
  | 17 => 185955296990125
  | 18 => -145793726705852
  | _ => 0

private def hi : ℕ → ℤ
  | 0 => 198422940262896
  | 1 => -193716632225723
  | 2 => -175261336008760
  | 3 => -107165358995754
  | 4 => 85155858313112
  | 5 => 127484797949833
  | 6 => 37476262917571
  | 7 => 185955297177833
  | 8 => -145793725483091
  | 9 => -12558103902388
  | 10 => 198422940263769
  | 11 => -193716632223747
  | 12 => -175261336001104
  | 13 => -107165358968918
  | 14 => 85155858370630
  | 15 => 127484798121609
  | 16 => 37476263167337
  | 17 => 185955297506108
  | 18 => -145793724786855
  | _ => 0

def neg (n : ℕ) : Bool :=
  [1,2,3,8,9,11,12,13,18].contains n

private theorem step : ∀ i : Fin 18,
    (lo i ≥ 0 ∧ lo i ^ 2 ≥ (2*scale - hi (i.val+1))*scale ∧
      hi i ^ 2 ≤ (2*scale - lo (i.val+1))*scale) ∨
    (hi i ≤ 0 ∧ hi i ^ 2 ≥ (2*scale - hi (i.val+1))*scale ∧
      lo i ^ 2 ≤ (2*scale - lo (i.val+1))*scale) := by decide

private theorem side : ∀ i : Fin 19, if neg i then hi i < 0 else 0 < lo i := by decide

def run {R : Type} [CommRing R] (t : R) : ℕ → R
  | 0 => t
  | n+1 => 2 - run t n ^ 2

private theorem seed : ∃ t : ℝ, F t = 0 ∧ lo 0 ≤ t*(scale:ℝ) ∧ t*(scale:ℝ) ≤ hi 0 := by
  let a : ℝ := 198422940262895 / 100000000000000
  let b : ℝ := 198422940262896 / 100000000000000
  have hf : Continuous (F (R := ℝ)) := by unfold F; fun_prop
  have h : (0:ℝ) ∈ Set.Icc (F a) (F b) := by
    constructor <;> norm_num [a,b,F]
  obtain ⟨t, ⟨l,r⟩, he⟩ :=
    intermediate_value_Icc (show a ≤ b by norm_num [a,b]) hf.continuousOn h
  refine ⟨t,he,?_⟩
  unfold a at l
  unfold b at r
  norm_num [lo, hi, scale]
  constructor <;> linarith

private theorem bounded (t : ℝ) (hl : lo 0 ≤ t*(scale:ℝ)) (hu : t*(scale:ℝ) ≤ hi 0)
    (n : ℕ) (hn : n < 19) :
    lo n ≤ run t n * (scale:ℝ) ∧ run t n * (scale:ℝ) ≤ hi n := by
  induction n with
  | zero => exact ⟨hl,hu⟩
  | succ n ih =>
    obtain ⟨l,u⟩ := ih (by omega)
    have hs : (0:ℝ) < scale := by norm_num [scale]
    have sq : (2*(scale:ℝ) - hi (n+1))*scale ≤ (run t n * scale)^2 ∧
        (run t n * scale)^2 ≤ (2*(scale:ℝ) - lo (n+1))*scale := by
      rcases step ⟨n, by omega⟩ with ⟨h,a,b⟩ | ⟨h,a,b⟩
      · have hl' : (0:ℝ) ≤ lo n := by exact_mod_cast h
        refine ⟨le_trans ?_ (pow_le_pow_left₀ hl' l 2),
          le_trans (pow_le_pow_left₀ (hl'.trans l) u 2) ?_⟩
        · exact_mod_cast a
        · exact_mod_cast b
      · have hu' : (hi n:ℝ) ≤ 0 := by exact_mod_cast h
        have A : (2*(scale:ℝ) - hi (n+1))*scale ≤ (hi n:ℝ)^2 := by exact_mod_cast a
        have B : (lo n:ℝ)^2 ≤ (2*(scale:ℝ) - lo (n+1))*scale := by exact_mod_cast b
        exact ⟨A.trans (by nlinarith only [hu',u]),
          le_trans (by nlinarith only [l, u.trans hu']) B⟩
    rw [run]
    constructor <;> apply le_of_mul_le_mul_right _ hs <;> linarith only [sq.1,sq.2]

theorem certificate : ∃ t : ℝ, F t = 0 ∧
    ∀ n : ℕ, n < 19 → (run t n < 0 ↔ neg n = true) := by
  obtain ⟨t,h,hl,hu⟩ := seed
  refine ⟨t,h,?_⟩
  intro n hn
  obtain ⟨l,u⟩ := bounded t hl hu n hn
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have s := side ⟨n,hn⟩
  dsimp only at s
  split at s
  · have h' : (hi n:ℝ) < 0 := by exact_mod_cast s
    exact iff_of_true (neg_of_mul_neg_left (u.trans_lt h') hs.le) (by assumption)
  · have h' : (0:ℝ) < lo n := by exact_mod_cast s
    exact iff_of_false (not_lt.mpr (pos_of_mul_pos_left (h'.trans_le l) hs.le).le)
      (by assumption)

end
end FirstPrimes.Signs
