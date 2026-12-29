import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Exact crossing counts under reflection. See mixed-reflection.md, §3. -/
namespace MixedReflection
open Finset

def hits (d lo hi a : ℕ) : Finset ℕ :=
  (range (hi+1)).filter fun j => lo ≤ j ∧ j ≡ a [MOD d]

private theorem reflect_mem {d lo hi a b j : ℕ}
    (he : lo + hi ≡ a + b [MOD d]) (hj : j ∈ hits d lo hi a) :
    lo + hi - j ∈ hits d lo hi b := by
  simp only [hits, mem_filter, mem_range] at hj ⊢
  refine ⟨by omega, by omega, ?_⟩
  apply Nat.ModEq.add_left_cancel hj.2.2
  rw [show j + (lo + hi - j) = lo + hi by omega]
  exact he

/-- Reflection across the middle of a closed interval exchanges the
two residue classes. Neither endpoint need be aligned to the period. -/
theorem reflected_counts {d lo hi a b : ℕ} (he : lo + hi ≡ a + b [MOD d]) :
    (hits d lo hi a).card = (hits d lo hi b).card := by
  have he' : lo + hi ≡ b + a [MOD d] := by rw [Nat.add_comm b]; exact he
  refine card_bij' (fun j _ => lo + hi - j) (fun j _ => lo + hi - j)
    (fun _ h => reflect_mem he h) (fun _ h => reflect_mem he' h) ?_ ?_
  all_goals
    intro j hj
    simp only [hits, mem_filter, mem_range] at hj
    change lo + hi - (lo + hi - j) = j
    omega

/-- An arbitrary finite set of crossing heights can be used. In §3 use
d = 2m and the positive unit heights up to k/s. -/
def crossings (d s k x : ℕ) (heights : Finset ℕ) : ℕ :=
  ∑ u ∈ heights, (hits d (u*s) k (u*x)).card

theorem inverse_counts {d s k x y : ℕ} (hk : d ∣ k)
    (hxy : x + y ≡ s [MOD d]) (heights : Finset ℕ) :
    crossings d s k x heights = crossings d s k y heights := by
  apply sum_congr rfl
  intro u _
  apply reflected_counts
  have h := (hxy.symm.mul_left u).add (Nat.modEq_zero_iff_dvd.mpr hk)
  rw [Nat.add_zero, Nat.mul_add] at h
  exact h

#print axioms reflected_counts
#print axioms inverse_counts

theorem floor_split {d s j : ℕ} (hd : 0 < d) (hs : 0 < s) (hj : j < d*s) (a : ℕ) :
    (1+a*s)*j/(d*s) = a*j/d + if (d - a*j%d)*s ≤ j then 1 else 0 := by
  have he : (1+a*s)*j = (j + (a*j%d)*s) + (d*s)*(a*j/d) := by
    have eq := congrArg (fun n : ℕ => n*s) (Nat.mod_add_div (a*j) d)
    dsimp at eq
    rw [Nat.add_mul] at eq
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm a s j, ← eq, ← Nat.add_assoc,
      Nat.mul_right_comm d (a*j/d) s]
  have hlt := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt (a*j) hd) hs
  rw [he, Nat.add_mul_div_left _ _ (Nat.mul_pos hd hs), Nat.add_comm _ (a*j/d),
    Nat.mul_sub_right_distrib]
  congr 1
  split
  · apply Nat.div_eq_of_lt_le
    · rw [Nat.one_mul]; omega
    · rw [Nat.succ_mul, Nat.one_mul]; omega
  · apply Nat.div_eq_of_lt_le
    · simp
    · simp only [zero_add, one_mul]; omega

theorem position {d r j a x : ℕ} (hr : r < d)
    (ha : Nat.Coprime a d) (hx : a*x+1 ≡ 0 [MOD d]) :
    j ≡ (d-r)*x [MOD d] ↔ r = a*j%d := by
  have e : a*((d-r)*x) + (d-r) ≡ 0 [MOD d] := by
    have g := hx.mul_left (d-r)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_zero, Nat.mul_left_comm] at g
    exact g
  have e' : r + (d-r) ≡ 0 [MOD d] := by
    rw [Nat.add_sub_of_le hr.le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have t := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (d-r)) (e.trans e'.symm)
  constructor
  · intro h
    exact ((Nat.mod_modEq (a*j) d).trans ((h.mul_left a).trans t)).symm.eq_of_lt_of_lt
      hr (Nat.mod_lt _ (by omega))
  · intro h
    apply Nat.ModEq.cancel_left_of_coprime ha.symm
    rw [h] at t ⊢
    exact (Nat.mod_modEq (a*j) d).symm.trans t.symm

theorem coprime_transfer {j u x d : ℕ} (h : j ≡ u*x [MOD d]) (hc : Nat.Coprime x d) :
    Nat.Coprime j d ↔ Nat.Coprime u d := by
  have e : Nat.gcd j d = Nat.gcd (u*x) d := by
    rw [Nat.gcd_comm j, Nat.gcd_comm (u*x), Nat.gcd_rec d j, Nat.gcd_rec d (u*x)]
    exact congrArg (fun v => Nat.gcd v d) h
  rw [Nat.coprime_iff_gcd_eq_one, e, ← Nat.coprime_iff_gcd_eq_one,
    Nat.coprime_mul_iff_left, and_iff_left hc]

def floors (d k a n : ℕ) : ℕ :=
  ∑ j ∈ range (k+1), if Nat.Coprime j d then a*j/n else 0

def extra (d s k x : ℕ) : ℕ :=
  ∑ r ∈ range d, if Nat.Coprime (d-r) d then (hits d ((d-r)*s) k ((d-r)*x)).card else 0

theorem expansion {d s k a x : ℕ} (hd : 0 < d) (hs : 0 < s) (hk : k < d*s)
    (ha : Nat.Coprime a d) (hc : Nat.Coprime x d) (hx : a*x+1 ≡ 0 [MOD d]) :
    floors d k (1+a*s) (d*s) = floors d k a d + extra d s k x := by
  have hsum : extra d s k x =
      ∑ r ∈ range d, ∑ j ∈ range (k+1),
        if Nat.Coprime (d-r) d ∧ (d-r)*s ≤ j ∧ j ≡ (d-r)*x [MOD d] then 1 else (0 : ℕ) := by
    apply sum_congr rfl
    intro r _
    by_cases h : Nat.Coprime (d-r) d
    · rw [if_pos h, hits, card_eq_sum_ones, sum_filter]
      apply sum_congr rfl
      intro j _
      split <;> split <;> tauto
    · simp [h]
  rw [hsum, sum_comm, floors, floors, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [sum_eq_single_of_mem (a*j%d) (mem_range.mpr (Nat.mod_lt _ hd))]
  · have g := (position (Nat.mod_lt (a*j) hd) ha hx).mpr rfl
    rw [floor_split hd hs (by omega : j < d*s) a]
    by_cases h : Nat.Coprime j d
    · have t := (coprime_transfer g hc).mp h
      rw [if_pos h, if_pos h]
      split <;> split <;> tauto
    · have t := mt (coprime_transfer g hc).mpr h
      simp [h,t]
  · intro r hr hne
    have t := position (mem_range.mp hr) ha hx (j := j)
    simp [t,hne]

/-- The two full floor sums have identical corrections, even as integers. -/
theorem inverse_floors {d s k a b x y : ℕ} (hd : 0 < d) (hs : 0 < s) (hk : k < d*s)
    (hk0 : d ∣ k) (ha : Nat.Coprime a d) (hb : Nat.Coprime b d)
    (cx : Nat.Coprime x d) (cy : Nat.Coprime y d)
    (hx : a*x+1 ≡ 0 [MOD d]) (hy : b*y+1 ≡ 0 [MOD d]) (hxy : x+y ≡ s [MOD d]) :
    floors d k (1+a*s) (d*s) + floors d k b d =
    floors d k (1+b*s) (d*s) + floors d k a d := by
  have same : extra d s k x = extra d s k y := by
    apply sum_congr rfl
    intro r _
    have h := (hxy.symm.mul_left (d-r)).add (Nat.modEq_zero_iff_dvd.mpr hk0)
    rw [Nat.add_zero, Nat.mul_add] at h
    rw [reflected_counts h]
  rw [expansion hd hs hk ha cx hx, expansion hd hs hk hb cy hy, same]
  omega

#print axioms expansion
#print axioms inverse_floors
end MixedReflection
