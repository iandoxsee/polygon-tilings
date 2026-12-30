import MaskThresholds
namespace FirstPrimes.MaskThresholds

def firstFour : Finset ℕ := {1,2,3,4}

lemma reduce_mask (N a : ℕ) (S : Finset ℕ) :
    bitSum N a S=bitSum N (a%N) S := by
  unfold bitSum mask folded
  simp only [Nat.mod_mul_mod]

lemma period85 (a k : ℕ) :
    bitSum 85 (a*2^k) firstFour=bitSum 85 (a*2^(k%8)) firstFour := by
  have h : (2:ℕ)^k%85=2^(k%8)%85 := by
    calc
      _ = (2^(k%8)*(2^8)^(k/8))%85 := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (2^8),show 2^8%85=1 by decide,one_pow,
        Nat.mod_eq_of_lt (by decide : 1<85),mul_one,Nat.mod_mod]
  have e : a*2^k%85=a*2^(k%8)%85 := by rw [Nat.mul_mod,h,←Nat.mul_mod]
  rw [reduce_mask 85 (a*2^k),e,←reduce_mask]

theorem fails85 (k : ℕ) :
    bitSum 85 (1*2^k) firstFour=0 ∧ bitSum 85 (5*2^k) firstFour=0 ∧
    bitSum 85 (17*2^k) firstFour=0 ∧ bitSum 85 11 firstFour=1 ∧
    bitSum 85 (3*2^2) firstFour=1 := by
  rw [period85 1 k,period85 5 k,period85 17 k]
  have h : ∀ i : Fin 8, bitSum 85 (1*2^i.val) firstFour=0 ∧
      bitSum 85 (5*2^i.val) firstFour=0 ∧ bitSum 85 (17*2^i.val) firstFour=0 ∧
      bitSum 85 11 firstFour=1 ∧ bitSum 85 (3*2^2) firstFour=1 := by decide
  exact h ⟨k%8,by omega⟩
end FirstPrimes.MaskThresholds
