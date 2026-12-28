import FirstPrimes.Signs

/-! Ten explicit real places and ten units realizing the individual sign changes. -/
namespace FirstPrimes.Signatures
open FirstPrimes.Index25 (F θ O fZ Fdoubling)
open FirstPrimes.Signs (run neg)
noncomputable section

abbrev Bit := ZMod 2

def bit (σ : O →+* ℝ) (u : Oˣ) : Bit := if σ (u:O) < 0 then 1 else 0

theorem bit_mul (σ : O →+* ℝ) (u v : Oˣ) :
    bit σ (u*v) = bit σ u + bit σ v := by
  have a : σ (u:O) ≠ 0 := (u.isUnit.map σ).ne_zero
  have b : σ (v:O) ≠ 0 := (v.isUnit.map σ).ne_zero
  unfold bit
  rw [Units.val_mul, map_mul]
  rcases a.lt_or_gt with h|h <;> rcases b.lt_or_gt with k|k
  · rw [if_neg (not_lt.mpr (mul_pos_of_neg_of_neg h k).le), if_pos h, if_pos k]
    decide
  · rw [if_pos (mul_neg_of_neg_of_pos h k), if_pos h, if_neg k.not_gt, add_zero]
  · rw [if_pos (mul_neg_of_pos_of_neg h k), if_neg h.not_gt, if_pos k, zero_add]
  · rw [if_neg (mul_pos h k).not_gt, if_neg h.not_gt, if_neg k.not_gt, add_zero]

theorem bit_one (σ : O →+* ℝ) : bit σ 1 = 0 := by simp [bit]

theorem bit_square (σ : O →+* ℝ) (u : Oˣ) : bit σ (u^2) = 0 := by
  rw [sq, bit_mul]
  exact (show ∀ x : Bit, x+x = 0 by decide) _

private theorem root_run {R : Type} [CommRing R] (x : R) (h : F x = 0) (n : ℕ) :
    F (run x n) = 0 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [run, Fdoubling, ih, zero_mul]

private theorem unit_run (n : ℕ) : IsUnit (run θ n) := by
  have h := Cyclic.theta_root
  let z := run θ n
  have e : F z = 0 := root_run θ h n
  apply isUnit_of_dvd_one
  refine ⟨z^9 - 10*z^7 + 35*z^5 - z^4 - 50*z^3 + 5*z^2 + 25*z - 5, ?_⟩
  change 1 = z * _
  unfold F at e
  linear_combination -e

def u (j : Fin 10) := (unit_run j).unit

private theorem place (t : ℝ) (ht : F t = 0) (i : Fin 10) :
    ∃ σ : O →+* ℝ, ∀ j : Fin 10, σ (u j : O) = run t (i.val+j.val) := by
  let a := run t i.val
  have hr : Polynomial.eval₂ (Int.castRingHom ℝ) a fZ = 0 := by
    let q := Polynomial.eval₂RingHom (Int.castRingHom ℝ) a
    have hh : q Polynomial.X = a := by
      change Polynomial.eval₂ (Int.castRingHom ℝ) a Polynomial.X = a
      simp
    change q (F Polynomial.X) = 0
    simp only [F, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, hh]
    exact root_run t ht _
  let σ := AdjoinRoot.lift _ _ hr
  have e (n : ℕ) : σ (run θ n) = run t (i.val+n) := by
    induction n with
    | zero => exact AdjoinRoot.lift_root hr
    | succ n ih => rw [run, map_sub, map_ofNat, map_pow, ih, Nat.add_succ, run.eq_2 t (i.val+n)]
  exact ⟨σ, fun j => e j.val⟩

private def entry (i j : Fin 10) : Bit := if neg (i.val + j.val) then 1 else 0

-- Inverse of the sign matrix, with indices read modulo 10.
set_option maxHeartbeats 1400000 in
private theorem inverse : ∀ i j : Fin 10,
    entry i (0-j) + entry i (1-j) + entry i (2-j) + entry i (3-j) +
      entry i (4-j) + entry i (6-j) + entry i (7-j) = if i = j then 1 else 0 := by
  decide

def single (j : Fin 10) : Oˣ :=
  u (0-j) * u (1-j) * u (2-j) * u (3-j) * u (4-j) * u (6-j) * u (7-j)

theorem individual : ∃ σ : Fin 10 → O →+* ℝ,
    ∀ i j : Fin 10, bit (σ i) (single j) = if i = j then 1 else 0 := by
  obtain ⟨t,ht,h⟩ := Signs.certificate
  choose σ hs using place t ht
  have he (i j : Fin 10) : bit (σ i) (u j) = entry i j := by
    unfold bit entry
    simp only [hs, h (i.val+j.val) (by omega)]
  refine ⟨σ, ?_⟩
  intro i j
  simp only [single, bit_mul, he]
  exact inverse i j

private theorem bit_prod (σ : O →+* ℝ) (s : Finset (Fin 10)) (a : Fin 10 → Oˣ) :
    bit σ (∏ i ∈ s, a i) = ∑ i ∈ s, bit σ (a i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, bit_one]
  | @insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, bit_mul, ih]

theorem all_patterns : ∃ σ : Fin 10 → O →+* ℝ,
    Function.Surjective (fun x : Oˣ => fun i => bit (σ i) x) := by
  obtain ⟨σ,h⟩ := individual
  refine ⟨σ,?_⟩
  intro b
  let a := fun j => if b j = 1 then single j else (1 : Oˣ)
  refine ⟨∏ j, a j, ?_⟩
  funext i
  change bit (σ i) (∏ j, a j) = b i
  rw [bit_prod, Finset.sum_eq_single i]
  · unfold a
    split
    · rw [h, if_pos rfl]; symm; assumption
    · rw [bit_one]
      exact (show ∀ x : Bit, x ≠ 1 → 0 = x by decide) _ (by assumption)
  · intro j _ hji
    unfold a
    split
    · rw [h, if_neg (Ne.symm hji)]
    · exact bit_one _
  · simp

end
end FirstPrimes.Signatures
