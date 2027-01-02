import Mathlib.Data.Nat.Totient

namespace Granville

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

/-- The small transition check does not even require testing primality. -/
private theorem smallStep :
    ∀ p : Fin 13, ∀ j : Fin 31, 2 ≤ p.val → 30 < p.val * j.val →
      12 ≤ (if p.val ∣ j.val then p.val else p.val-1) * j.val.totient := by
  decide +kernel

/-- The real cyclotomic degree above index 30 is at least six. -/
theorem phiTwelve {n : ℕ} (hn : 30 < n) : 12 ≤ n.totient := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have htwo := hp.two_le
    have hm : 0 < m := Nat.pos_of_mul_pos_left (show 0 < p*m by omega)
    have hlt : m < p*m := by
      have := Nat.mul_le_mul_right m htwo
      omega
    have pos := Nat.totient_pos.mpr hm
    have lower := Nat.totient_super_multiplicative p m
    rw [Nat.totient_prime hp] at lower
    by_cases hbig : 30 < m
    · have h := ih m hlt hbig
      exact le_trans (by simpa using Nat.mul_le_mul (show 1 ≤ p-1 by omega) h) lower
    by_cases hlarge : 13 ≤ p
    · exact le_trans (by simpa using Nat.mul_le_mul (show 12 ≤ p-1 by omega) pos) lower
    have step : 12 ≤ (if p ∣ m then p else p-1) * m.totient :=
      smallStep ⟨p,by omega⟩ ⟨m,by omega⟩ htwo hn
    split at step
    next h => rw [Nat.totient_mul_of_prime_of_dvd hp h]; exact step
    next => exact step.trans lower

#print axioms phiTwelve
end Granville
