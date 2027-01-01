import CollapseHeight
open Finset
namespace Granville

/-- A short simultaneous integer kernel vector for polynomial jet rows.
    The l1 bound applies after clearing all denominators in a row. -/
theorem branchBox {m n B H : ℕ} (a : Fin m → Fin n → ℤ)
    (l1 : ∀ i, ∑ j, |a i j| ≤ (B:ℤ))
    (room : 2*m < n) (high : 2*B+1 ≤ H) :
    ∃ v : Fin n → ℤ, (∃ j, v j ≠ 0) ∧ (∀ j, |v j| ≤ (H:ℤ)) ∧
      ∀ i, ∑ j, a i j * v j = 0 := by
  let f (x : Fin n → Fin (H+1)) (i : Fin m) := ∑ j, a i j * (x j).val
  have size (x : Fin n → Fin (H+1)) (i : Fin m) :
      |f x i| ≤ (B:ℤ)*H := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ j, |a i j| * (H:ℤ) := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ (x j).isLt)
          (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (l1 i) (by positivity)
  let code (x : Fin n → Fin (H+1)) (i : Fin m) : Fin (2*B*H+1) :=
    ⟨(f x i + (B:ℤ)*H).toNat, by
      have ub := (abs_le.mp (size x i)).2
      have pos : f x i + (B:ℤ)*H ≤ ((2*B*H:ℕ):ℤ) := by push_cast; linarith
      omega⟩
  have bad : ¬Function.Injective code := by
    intro inj
    have h := Fintype.card_le_of_injective code inj
    simp only [Fintype.card_fun,Fintype.card_fin] at h
    have low : 2*B*H+1 ≤ (H+1)^2 := by nlinarith [Nat.mul_le_mul_right H high]
    have b := h.trans (Nat.pow_le_pow_left low m)
    rw [←pow_mul] at b
    exact (Nat.pow_lt_pow_right (by omega) room).not_ge b
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,e,ne⟩ := bad
  refine ⟨fun j => ((x j).val:ℤ) - (y j).val, ?_, ?_, ?_⟩
  · by_contra! h
    exact ne (funext fun j => Fin.ext (by have := h j; omega))
  · intro j
    have u := (x j).isLt
    have v := (y j).isLt
    change |((x j).val:ℤ) - (y j).val| ≤ (H:ℤ)
    exact abs_le.mpr (by omega)
  · intro i
    have eq := congrArg Fin.val (congrFun e i)
    change (f x i + (B:ℤ)*H).toNat = (f y i + (B:ℤ)*H).toNat at eq
    have hx := (abs_le.mp (size x i)).1
    have hy := (abs_le.mp (size y i)).1
    simp only [mul_sub,sum_sub_distrib]
    change f x i - f y i = 0
    omega

/-- Some actually occupied branch has small order. -/
theorem shortBranch (s : Finset ℕ) (v : ℕ → ℕ) (E t : ℕ)
    (nonempty : s.Nonempty) (ratio : E ≤ 16*s.card)
    (budget : 2*(∑ i ∈ s, v i) ≤ 3*t*E) :
    ∃ i ∈ s, v i ≤ 24*t := by
  by_contra! h
  have low : (∑ _i ∈ s, 24*t) < ∑ i ∈ s, v i :=
    Finset.sum_lt_sum_of_nonempty nonempty h
  rw [sum_const,smul_eq_mul] at low
  nlinarith [Nat.mul_le_mul_left (3*t) ratio]

#print axioms branchBox
#print axioms shortBranch
end Granville
