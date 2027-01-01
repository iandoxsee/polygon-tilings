import Std

/-! Totient check and arithmetic for the second, quadratic-over-rational,
specialization. Euler-product estimates and height bounds enter as hypotheses. -/
namespace HeightCap

def phi (n : Nat) : Nat :=
  ((List.range n).filter (fun i => i.gcd n == 1)).length

/-- Inputs are either at most two prime factors, or the estimate
    φ ≥ 2^ω √(n/30) with at least three prime factors. -/
theorem phi_square {n f : Nat} (hn : 30 < n)
    (cases : n ≤ 3*f ∨ 64*n ≤ 30*f^2) :
    16*n ≤ 9*f^2 := by
  rcases cases with small|large
  · have a := Nat.mul_le_mul_right n (show 16 ≤ n by omega)
    have b := Nat.pow_le_pow_left small 2
    rw [Nat.mul_pow, Nat.pow_two n] at b
    omega
  · omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem finite_check : (List.range 69).all (fun n => decide (n ≤ 30 ∨ 12 ≤ phi n)) = true := by
  decide +kernel

theorem phi_min {n : Nat} (hn : 30 < n) (h : 16*n ≤ 9*(phi n)^2) :
    12 ≤ phi n := by
  by_cases hs : phi n ≤ 11
  · have small := Nat.pow_le_pow_left hs 2
    have ht := List.all_eq_true.mp finite_check n (List.mem_range.mpr (by omega))
    exact (of_decide_eq_true ht).resolve_left (by omega)
  · omega

/-- 2 ε n ≤ φ/6 when ε = 1/(18 B³) and B > 0. -/
theorem loss {n f B : Nat} (hn : n ≤ 4*B^6) (sq : 16*n ≤ 9*f^2) :
    2*n ≤ 3*B^3*f := by
  have h : (2*n)^2 ≤ (3*B^3*f)^2 := by
    calc
      (2*n)^2 = 4*n*n := by rw [Nat.mul_pow, Nat.pow_two n, Nat.mul_assoc]
      _ ≤ 4*n*(4*B^6) := Nat.mul_le_mul_left _ hn
      _ = 16*n*B^6 := by
        rw [← Nat.mul_assoc, Nat.mul_right_comm 4 n 4]
      _ ≤ 9*f^2*B^6 := Nat.mul_le_mul_right _ sq
      _ = (3*B^3*f)^2 := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_right_comm 9]
  by_cases bad : 3*B^3*f < 2*n
  · have g := Nat.mul_lt_mul_of_lt_of_lt bad bad
    rw [Nat.pow_two, Nat.pow_two] at h
    omega
  · omega

/-- Scaled height cap. H, D and A represent h, the second constant, and 1,
    in common units. The premise is the coarsened bound under failure
    after 3√30/2 ≤ 33/4 and log 2 ≤ 1. -/
theorem cap {f H D A : Nat} (hf : 12 ≤ f)
    (obstruction : 4*f*H ≤ 24*D + 48*A + 33*f*A) :
    2*H ≤ D + 20*A := by
  have hd := Nat.mul_le_mul_right D hf
  have ha := Nat.mul_le_mul_right A hf
  apply Nat.le_of_mul_le_mul_left _ (show 0 < f by omega)
  rw [Nat.mul_add, Nat.mul_left_comm f 2, Nat.mul_left_comm f 20]
  rw [Nat.mul_assoc 4, Nat.mul_assoc 33] at obstruction
  omega

#print axioms phi_square
#print axioms phi_min
#print axioms loss
#print axioms cap

/-- Combine the two Euler estimates, the kernel totient check, and
    the scaled obstruction before absorbing the ε term. -/
theorem combined {n B H D A : Nat} (hn : 30 < n) (up : n ≤ 4*B^6)
    (cases : n ≤ 3*phi n ∨ 64*n ≤ 30*(phi n)^2)
    (failure : (9*B^3)*(4*phi n*H) ≤ (9*B^3)*(24*H + 8*D + 16*A + 11*phi n*A) + 4*n*H) :
    2*H ≤ D + 20*A := by
  have sq := phi_square hn cases
  have hf := phi_min hn sq
  have low := loss up sq
  let J := 9*B^3
  have jp : 0 < J := by
    have p : 0 < B := by
      by_cases h : B = 0
      · simp [h] at up; omega
      omega
    exact Nat.mul_pos (by decide) (Nat.pow_pos p)
  have lo : 6*n ≤ J * phi n := by
    unfold J
    rw [Nat.mul_assoc]
    rw [Nat.mul_assoc] at low
    omega
  have one := Nat.mul_le_mul_right H lo
  have two := Nat.mul_le_mul_left J (Nat.mul_le_mul_right H hf)
  apply cap hf
  apply Nat.le_of_mul_le_mul_left _ jp
  change J*(4*phi n*H) ≤ J*(24*H + 8*D + 16*A + 11*phi n*A) + 4*n*H at failure
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm J] at failure one two ⊢
  omega

#print axioms combined

end HeightCap
