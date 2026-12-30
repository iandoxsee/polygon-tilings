import FirstPrimes.Transfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The endpoint implications of rough-lift.md. All real losses and thresholds
are quantified. The short-list estimate itself and the earlier reciprocity
and interval theorems enter as hypotheses in 'witnessAtEnds'.
-/

noncomputable section
namespace FirstPrimes.EndpointGap

/-- Arithmetic of the last incomplete q-block. Use signed real lengths
so that subtraction is exact even at the constant cutoff. -/
theorem blockBounds (p q K : ℕ) (hq : 0 < q) :
    let X : ℝ := (p:ℝ)*q - 2*K - 2
    let Y : ℝ := (p:ℝ) - 2*(↑(K/q) : ℝ) - 2
    (q:ℝ)*Y ≤ X ∧ X < (q:ℝ)*(Y+2) := by
  have he : (↑(K%q) : ℝ) + q*(↑(K/q) : ℝ) = K := by
    exact_mod_cast Nat.mod_add_div K q
  have hl : (↑(K%q) : ℝ) + 1 ≤ q := by
    exact_mod_cast Nat.mod_lt K hq
  have hn : 0 ≤ (↑(K%q) : ℝ) := Nat.cast_nonneg _
  dsimp only
  constructor <;> linarith

private theorem third_sum {m : ℝ} (hm : 0 < m) :
    m^(1/3:ℝ)*m^(2/3:ℝ) = m := by
  rw [←Real.rpow_add hm, show (1/3:ℝ)+2/3=1 by norm_num, Real.rpow_one]

/-- In the only range where q alone may fail to give the desired bound,
the smaller factor lies above the cube root. -/
theorem forceThird {p q m : ℝ} (hm : 0 < m) (hpq : 0 < q) (e : m = p*q)
    (hq : q ≤ m^(2/3:ℝ)) : m^(1/3:ℝ) ≤ p := by
  apply le_of_mul_le_mul_right _ hpq
  exact (mul_le_mul_of_nonneg_left hq
    (Real.rpow_pos_of_pos hm (1/3:ℝ)).le).trans_eq ((third_sum hm).trans e)

/-- q times the cube root of p dominates the two-thirds power of pq. -/
theorem productBound {p q m : ℝ} (hp : 0 < p) (hpq : p ≤ q) (e : m = p*q) :
    m^(2/3:ℝ) ≤ q*p^(1/3:ℝ) := by
  have hq := hp.trans_le hpq
  have h : p^(1/3:ℝ) ≤ q^(1/3:ℝ) :=
    Real.rpow_le_rpow hp.le hpq (by norm_num)
  rw [e,Real.mul_rpow hp.le hq.le]
  calc
    _ = p^(1/3:ℝ)*p^(1/3:ℝ)*q^(2/3:ℝ) := by
      rw [← Real.rpow_add hp, show (1/3:ℝ)+1/3=2/3 by norm_num]
    _ ≤ p^(1/3:ℝ)*q^(1/3:ℝ)*q^(2/3:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
        (Real.rpow_pos_of_pos hp _).le) (Real.rpow_pos_of_pos hq _).le
    _ = _ := by rw [mul_assoc, third_sum hq, mul_comm]

/-- The prime case of (1) suffices directly. No upper bound on q/p or
hypothesis on the ratio of logarithms occurs. -/
theorem twoThirds {p q m X Y η : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hm : 1 ≤ m) (e : m = p*q) (hη : 0 ≤ η)
    (block : q*Y ≤ X) (edge : X ≤ m^(2/3:ℝ) → q ≤ X)
    (shortList : m^(1/3:ℝ) ≤ p → m^(-η)*min (p^(1/2:ℝ)) (p^(1/3:ℝ)) < Y) :
    m^(2/3-η) < X := by
  have mp := zero_lt_one.trans_le hm
  have pp := zero_lt_one.trans_le hp
  have qp := pp.trans_le hpq
  by_contra! small
  have xq := small.trans (Real.rpow_le_rpow_of_exponent_le hm
    (show (2/3:ℝ)-η ≤ 2/3 by linarith))
  have hl := shortList (forceThird mp qp e ((edge xq).trans xq))
  rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le hp
    (show (1/3:ℝ) ≤ 1/2 by norm_num))] at hl
  have h : m^(2/3-η) < X := calc
    m^(2/3-η) = m^(2/3:ℝ)*m^(-η) := by rw [sub_eq_add_neg, Real.rpow_add mp]
    _ ≤ q*p^(1/3:ℝ)*m^(-η) := mul_le_mul_of_nonneg_right
      (productBound pp hpq e) (Real.rpow_pos_of_pos mp _).le
    _ = q*(m^(-η)*p^(1/3:ℝ)) := by ring
    _ < q*Y := mul_lt_mul_of_pos_left hl qp
    _ ≤ X := block
  exact h.not_ge small

/-- The records to which the paper inputs will be applied. Numerical bounds
are over the product of distinct odd primes, never over the full index. -/
structure Sample where
  P : ℤ
  Q : ℤ
  p : ℕ
  q : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  K : ℕ
  pp : p.Prime
  pq : q.Prime
  lower : 5 ≤ p
  lt : p < q
  ha : 0 < a
  hb : 0 < b

namespace Sample
def n (z : Sample) : ℕ := 2^z.c * z.p^z.a * z.q^z.b
def m (z : Sample) : ℝ := (z.p:ℝ)*z.q
def h (z : Sample) : ℝ := (z.m-1)/2
def X (z : Sample) : ℝ := z.m-2*z.K-2
def Y (z : Sample) : ℝ := (z.p:ℝ)-2*(↑(z.K/z.q):ℝ)-2
def Witness (z : Sample) : Prop := ∃ l, Lucas.OddAt z.P (-z.Q) l z.n

theorem rad_ge (z : Sample) : 1 ≤ z.m := by
  have hp : (1:ℝ) ≤ z.p := by exact_mod_cast z.pp.pos
  have hq : (1:ℝ) ≤ z.q := by exact_mod_cast z.pq.pos
  exact one_le_mul_of_one_le_of_one_le hp hq

theorem x_eq (z : Sample) : z.X = 2*(z.h-z.K)-1 := by
  unfold X h
  ring
end Sample

/-- The parameter 'fold' is the graph of the sign-fold construction.
Its arithmetic validity is a paper input, as is the predicate 'oddOld'
specifying odd valuation at q in the cyclotomic factor. -/
def InScope (fold : Sample → Prop) (z : Sample) : Prop :=
  IsCoprime z.P z.Q ∧ z.P ≠ 0 ∧ z.Q % 4 = 2 ∧ z.P^2 < 4*z.Q ∧
  z.n ≠ z.p*z.q ∧ z.n ≠ 2*(z.p*z.q) ∧ z.n ≠ 4*(z.p*z.q) ∧
  (z.K : ℝ) ≤ z.h ∧ fold z

def Uniform (fold F : Sample → Prop) : Prop :=
  ∃ T : ℝ, ∀ z : Sample, T ≤ z.m → InScope fold z → F z

/-- A simultaneous threshold for all coefficients and exponents, obtained
from the five independent estimates named below. No assumption decides
which old valuation branch is active. -/
theorem witnessAtEnds (fold oddOld : Sample → Prop)
    (constant : Uniform fold (fun z => ¬ z.Witness →
      0 < (z.K:ℝ) ∧ (z.K:ℝ) < z.h))
    (evenGap : ∀ δ : ℝ, 0 < δ → Uniform fold (fun z =>
      ¬ z.Witness → ¬ oddOld z → 0 < (z.K:ℝ) → (z.K:ℝ) < z.h →
      z.m^(1-δ) < min (z.K:ℝ) (z.h-z.K)))
    (zeroEnd : ∀ δ : ℝ, 0 < δ → Uniform fold (fun z =>
      ¬ z.Witness → oddOld z → z.m^(1-δ) < (z.K:ℝ)))
    (edge : Uniform fold (fun z =>
      ¬ z.Witness → oddOld z → 0 < (z.K:ℝ) → (z.K:ℝ) < z.h →
      z.X ≤ z.m^(2/3:ℝ) → (z.q:ℝ) ≤ z.X))
    (shortList : ∀ δ : ℝ, 0 < δ → Uniform fold (fun z =>
      ¬ z.Witness → oddOld z → z.m^(1/3:ℝ) ≤ (z.p:ℝ) →
      z.m^(-δ)*min ((z.p:ℝ)^(1/2:ℝ)) ((z.p:ℝ)^(1/3:ℝ)) < z.Y))
    (η : ℝ) (hη : 0 < η) :
    Uniform fold (fun z =>
      (z.K:ℝ) ≤ z.m^(1-η) ∨ z.h-z.K ≤ z.m^(2/3-η) → z.Witness) := by
  obtain ⟨A,hA⟩ := constant
  obtain ⟨B,hB⟩ := evenGap η hη
  obtain ⟨C,hC⟩ := zeroEnd η hη
  obtain ⟨D,hD⟩ := edge
  have half : 0 < η/2 := half_pos hη
  obtain ⟨E,hE⟩ := shortList (η/2) half
  refine ⟨max (max (max A B) (max C D)) (max E ((2:ℝ)^(2/η))), ?_⟩
  intro z ht hz near
  simp only [max_le_iff] at ht
  obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩,he,hscale⟩ := ht
  by_contra bad
  obtain ⟨hl,hr⟩ := hA z ha hz bad
  by_cases old : oddOld z
  · rcases near with low | high
    · exact (hC z hc hz bad old).not_ge low
    have p1 : (1:ℝ) ≤ z.p := by exact_mod_cast z.pp.pos
    have pq : (z.p:ℝ) ≤ z.q := by exact_mod_cast z.lt.le
    have gap := twoThirds p1 pq z.rad_ge rfl half.le
      (blockBounds z.p z.q z.K z.pq.pos).1 (hD z hd hz bad old hl hr)
      (hE z he hz bad old)
    have scale : 2 ≤ z.m^(η/2) := by
      have aux := Real.rpow_le_rpow
        (Real.rpow_pos_of_pos (show (0:ℝ)<2 by norm_num) _).le hscale half.le
      rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2),
          show (2/η)*(η/2) = 1 by field_simp, Real.rpow_one] at aux
      exact aux
    have mpos := zero_lt_one.trans_le z.rad_ge
    have contra : z.X ≤ z.m^(2/3-η/2) := calc
      z.X = 2*(z.h-z.K)-1 := z.x_eq
      _ ≤ 2*z.m^(2/3-η) := by linarith
      _ ≤ z.m^(η/2)*z.m^(2/3-η) :=
        mul_le_mul_of_nonneg_right scale (Real.rpow_pos_of_pos mpos _).le
      _ = z.m^(2/3-η/2) := by rw [←Real.rpow_add mpos]; congr 1; ring
    exact gap.not_ge contra
  · have gap := hB z hb hz bad old hl hr
    rcases near with low | high
    · exact gap.not_ge ((min_le_left _ _).trans low)
    · exact gap.not_ge ((min_le_right _ _).trans (high.trans
        (Real.rpow_le_rpow_of_exponent_le z.rad_ge (by linarith))))

#print axioms blockBounds
#print axioms forceThird
#print axioms productBound
#print axioms twoThirds
#print axioms witnessAtEnds
end FirstPrimes.EndpointGap
