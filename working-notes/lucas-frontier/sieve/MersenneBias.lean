import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sign orbit obstruction. A separation between two grouped masses
gives bias of order b^(-1/2), while one complete orbit gives exactly -1/b.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.MersenneBias
open Finset
noncomputable section

variable {V J I B : Type*} [AddGroup V] [Fintype V] [Fintype J] [Fintype I] [Fintype B]

structure Signs (V J : Type*) [AddGroup V] where
  f : J → V → ℝ
  add : ∀ i x y, f i (x+y) = f i x * f i y
  sign : ∀ i x, f i x * f i x = 1
  inj : Function.Injective f
  nontriv : ∀ i, ∃ x, f i x ≠ 1

omit [Fintype J] in
theorem orth (C : Signs V J) [DecidableEq J] (i j : J) :
    ∑ x, C.f i x * C.f j x = if i=j then (Fintype.card V : ℝ) else 0 := by
  split_ifs with h
  · subst j; simp [C.sign]
  have he : ∃ t, C.f i t ≠ C.f j t := by
    by_contra! eq
    exact h (C.inj (funext eq))
  obtain ⟨t,ht⟩ := he
  have ht' : C.f i t * C.f j t ≠ 1 := by
    intro e
    apply ht
    calc C.f i t = C.f i t * (C.f j t * C.f j t) := by rw [C.sign, mul_one]
         _ = C.f j t := by rw [← mul_assoc,e,one_mul]
  have eq := Equiv.sum_comp (Equiv.addRight t) (fun x => C.f i x * C.f j x)
  simp only [Equiv.coe_addRight, C.add,
    mul_mul_mul_comm (C.f i _) (C.f i t), ← sum_mul] at eq
  exact (mul_eq_zero.mp (show (∑ x, C.f i x * C.f j x) *
    (C.f i t * C.f j t - 1) = 0 by rw [mul_sub,mul_one,eq,sub_self])).resolve_right
      (sub_ne_zero.mpr ht')

def total (C : Signs V J) (a : J → ℝ) (x : V) := ∑ i, a i * C.f i x

theorem parseval (C : Signs V J) (a : J → ℝ) :
    ∑ x, total C a x ^ 2 = (Fintype.card V : ℝ) * ∑ i, a i ^ 2 := by
  classical
  have h (i : J) : ∑ x, C.f i x * total C a x = a i * Fintype.card V := by
    simp only [total, mul_sum, mul_left_comm (C.f i _) (a _)]
    rw [sum_comm]
    simp only [← mul_sum, orth, mul_ite, mul_zero, Fintype.sum_ite_eq]
  simp only [sq]
  conv_lhs => arg 2; ext x; lhs; unfold total
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, h]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- a includes the zero weights of unused orbits. -/
def avg (C : Signs V (I × B)) (a : I → ℝ) (x : V) :=
  total C (fun i => a i.1) x / Fintype.card B

theorem energy [Nonempty B] (C : Signs V (I × B)) (a : I → ℝ) :
    (Fintype.card B : ℝ) * ∑ x, avg C a x ^ 2 = (Fintype.card V : ℝ) * ∑ i, a i ^ 2 := by
  have hb : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, div_pow]
  simp only [div_eq_mul_inv, ← sum_mul, parseval, Fintype.sum_prod_type, sum_const,
    card_univ,nsmul_eq_mul, ← mul_sum]
  rw [← mul_assoc, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero 2 hb)]
  ring

omit [Fintype V] in
theorem at_zero [Nonempty B] (C : Signs V (I × B)) (a : I → ℝ) (ha : ∑ i, a i = 1) :
    avg C a 0 = 1 := by
  have hf (i : I × B) : C.f i 0 = 1 := by
    simpa only [zero_add,C.sign] using C.add i 0 0
  have hb : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg,total,hf,mul_one,Fintype.sum_prod_type,sum_const,card_univ,
    nsmul_eq_mul, ← mul_sum,ha,div_self hb]

theorem variance (a : I → ℝ) (ha : ∑ i, a i = 1) {i j : I} (h : i ≠ j) :
    (Fintype.card I : ℝ) * (a i - a j)^2 ≤
      2 * ((Fintype.card I : ℝ) * (∑ k, a k ^ 2) - 1) := by
  let u : ℝ := Fintype.card I
  letI : Nonempty I := ⟨i⟩
  have hu : 0 < u := by unfold u; exact_mod_cast Fintype.card_pos
  have calc1 : ∑ k, (u * a k - 1)^2 = u^2 * (∑ k, a k^2) - u := by
    simp only [sub_sq, mul_pow, mul_one, one_pow, sum_add_distrib, sum_sub_distrib,
      sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ha]
    dsimp [u]
    ring
  have le := add_le_sum (s := (univ : Finset I)) (f := fun k => (u*a k-1)^2)
    (fun k _ => sq_nonneg _) (mem_univ i) (mem_univ j) h
  rw [calc1] at le
  change u * _ ≤ 2 * (u * _ - 1)
  apply le_of_mul_le_mul_left _ hu
  nlinarith only [le, sq_nonneg (u*a i-1 + (u*a j-1))]

theorem contrast [Nonempty B] (C : Signs V (I × B)) (a : I → ℝ)
    (ha : ∑ i, a i = 1)
    (hc : Fintype.card V = 1 + Fintype.card I * Fintype.card B)
    {i j : I} (h : i ≠ j) :
    ∃ x : V, x ≠ 0 ∧ (a i - a j)^2 ≤ 2 * Fintype.card B * avg C a x ^ 2 := by
  classical
  let b : ℝ := Fintype.card B
  let u : ℝ := Fintype.card I
  let S := (univ : Finset V).erase 0
  have hs : (S.card : ℝ) = u*b := by
    dsimp [S,u,b]
    rw [card_erase_of_mem (mem_univ _),card_univ,hc,Nat.add_sub_cancel_left,Nat.cast_mul]
  have hb : 0 < b := by unfold b; exact_mod_cast Fintype.card_pos
  haveI : Nonempty I := ⟨i⟩
  have hu : 0 < u := by unfold u; exact_mod_cast Fintype.card_pos
  have hS : S.Nonempty := card_pos.mp (by
    have h' : (0:ℝ) < S.card := hs.symm ▸ mul_pos hu hb
    exact_mod_cast h')
  by_contra! hl
  have lt : ∑ x ∈ S, 2*b * avg C a x ^ 2 < ∑ _x ∈ S, (a i-a j)^2 :=
    sum_lt_sum_of_nonempty hS fun x hx => hl x (mem_erase.mp hx).1
  rw [← mul_sum,sum_const,nsmul_eq_mul,hs] at lt
  have he := energy C a
  rw [← sum_erase_add _ _ (mem_univ (0:V)), at_zero C a ha, hc, Nat.cast_add,
    Nat.cast_one, Nat.cast_mul] at he
  change b * ((∑ x ∈ S, avg C a x ^ 2) + 1 ^ 2) = (1 + u*b) * _ at he
  have hv := variance a ha h
  change u * _ ≤ 2 * (u * _ - 1) at hv
  have na : 0 ≤ ∑ k, a k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [he,lt,mul_le_mul_of_nonneg_left hv hb.le,na]

/-- Unused orbits have weight zero. A lower bound on differences between
disjoint subset sums therefore works for every grouping, including a
grouping into a single occupied orbit when others are available. -/
theorem grouped [Nonempty B] [Nontrivial I] [DecidableEq I]
    (C : Signs V (I × B))
    (hc : Fintype.card V = 1 + Fintype.card I * Fintype.card B)
    {P : Type*} [Fintype P] [Nonempty P] (f : P → I) (w : P → ℝ)
    (hw : ∑ p, w p = 1) {δ : ℝ}
    (sep : ∀ s t : Finset P, s.Nonempty → Disjoint s t →
      δ ^ 2 ≤ ((∑ p ∈ s, w p) - ∑ p ∈ t, w p)^2) :
    ∃ x : V, x ≠ 0 ∧ δ ^ 2 ≤ 2 * Fintype.card B *
      avg C (fun i => ∑ p with f p = i, w p) x ^ 2 := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨j,hj⟩ := exists_ne (f p)
  obtain ⟨x,hx,hb⟩ := contrast C (fun i => ∑ p with f p = i, w p) ((sum_fiberwise univ f w).trans hw) hc hj
  refine ⟨x,hx, le_trans ?_ hb⟩
  rw [sub_sq_comm]
  apply sep
  · exact ⟨p, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · exact disjoint_left.mpr fun _ h₁ h₂ =>
      hj ((mem_filter.mp h₂).2.symm.trans (mem_filter.mp h₁).2)

/-- In a complete single orbit of N-1 nontrivial characters every
nonzero vector has sum -1, hence mean -1/(N-1). -/
theorem simplex (C : Signs V B) (hc : Fintype.card V = 1 + Fintype.card B)
    (x : V) (hx : x ≠ 0) : ∑ i, C.f i x = -1 := by
  have hz (i : B) : ∑ x, C.f i x = 0 := by
    obtain ⟨t,ht⟩ := C.nontriv i
    have ht' := Equiv.sum_comp (Equiv.addRight t) (C.f i)
    simp only [Equiv.coe_addRight, C.add, ← sum_mul] at ht'
    exact (mul_eq_zero.mp (show (∑ x, C.f i x) * (C.f i t-1) = 0 by
      rw [mul_sub,mul_one,ht',sub_self])).resolve_right (sub_ne_zero.mpr ht)
  have h0 (i : B) : C.f i 0 = 1 := by
    simpa only [zero_add,C.sign] using C.add i 0 0
  have hn : ∑ x, ∑ i, C.f i x = 0 := by rw [sum_comm]; simp [hz]
  have he := parseval C (fun _ => 1)
  simp only [total,one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  let M (v : V) := ∑ i, C.f i v
  have h₀ : M 0 = Fintype.card B := by simp [M,h0]
  have ha : (∑ v, (M v + 1)^2) = (M 0 + 1)^2 := by
    rw [h₀]
    simp only [add_sq, M, mul_one, one_pow, sum_add_distrib, ← mul_sum, hn, he,
      sum_const, card_univ, nsmul_eq_mul,hc,Nat.cast_add,Nat.cast_one]
    ring
  have le := add_le_sum (s := (univ : Finset V)) (f := fun v => (M v + 1)^2)
    (fun _ _ => sq_nonneg _) (mem_univ x) (mem_univ 0) hx
  rw [ha] at le
  change M x = -1
  nlinarith

#print axioms orth
#print axioms parseval
#print axioms energy
#print axioms contrast
#print axioms grouped
#print axioms simplex

end
end FirstPrimes.MersenneBias
