import RationalTriple
import PhiTwelve

noncomputable section
namespace Granville.RationalTriple
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real

variable {n a b c v q d u o : ℕ} {H η : ℝ}

/-- The logarithmic radical budget includes the old layer only once,
regardless of the number of distinct factors of n. -/
theorem budget (hn : 30 < n) (h1 : 1 ≤ H)
    (hv : (v:ℝ) ≤ 2*H^n) (hq : (q:ℝ) ≤ H^2)
    (hd : (d:ℝ) ≤ 4*H^2) (hu : (u:ℝ) ≤ 2*H^n)
    (ho : (o:ℝ) ≤ (2*H)^(n-n.totient-1))
    (rad : (radical (a*b*c))^2 ≤ (4*v*q*d)^2 * (o*n*u))
    (rp : 0 < (radical (a*b*c):ℝ)) :
    2*log (radical (a*b*c)) ≤
      (4*(n:ℝ) - n.totient + 7)*log H + 2*n + 11 := by
  have hp : 0 < H := by linarith
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have r : (radical (a*b*c):ℝ)^2 ≤
      (4*(2*H^n)*H^2*(4*H^2))^2 * ((2*H)^(n-n.totient-1)*(n:ℝ)*(2*H^n)) := by
    have cast := Nat.cast_le (α := ℝ) |>.mpr rad
    push_cast at cast
    apply cast.trans
    gcongr
  have lr := log_le_log (by positivity) r
  simp only [log_pow] at lr
  have n1 : n.totient ≤ n - 1 := Nat.le_sub_one_of_lt (Nat.totient_lt n (by omega))
  have nn : ((n-n.totient-1:ℕ):ℝ) = n-(n.totient:ℝ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have aux : log (4:ℝ) = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
  repeat rw [log_mul (by positivity) (by positivity)] at lr
  simp only [log_pow, Nat.cast_ofNat, nn] at lr
  repeat rw [log_mul (by positivity) (by positivity)] at lr
  simp only [log_pow, Nat.cast_ofNat, aux] at lr
  have l2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have nn' : 0 ≤ (n:ℝ)-n.totient-1 := nn ▸ Nat.cast_nonneg (n-n.totient-1)
  nlinarith only [lr, mul_le_mul_of_nonneg_left l2 nn', l2, log_le_self np.le,
    Nat.cast_nonneg (α := ℝ) n.totient]

def box (η : ℝ) (n : ℕ) : ℕ := 2^(2*(heightThreshold η+4*n))

/-- The exponent loss can depend on n because the independent tail
already bounds n. This avoids requiring any uniform rational abc rate. -/
theorem cap (hn : 30 < n) (h1 : 1 ≤ H) (ep : 0 < η) (es : η < 1/2)
    (fit : 4*(n:ℝ)*η ≤ n.totient - (8:ℝ))
    (ha : 0<a) (hb : 0<b) (s : a+b=c) (cop : a.Coprime b)
    (hc : H^(2*n) ≤ 4*(c:ℝ))
    (cost : 0 < (radical (a*b*c):ℝ) →
      2*log (radical (a*b*c)) ≤
       (4*(n:ℝ)-n.totient+7)*log H + 2*n + 11) :
    H ≤ (box η n : ℝ) := by
  have hh : 0 < H := by linarith
  have hl := log_nonneg h1
  have cp : (0:ℝ)<c := by exact_mod_cast (by omega : 0<c)
  have big : (31:ℝ) ≤ n := by exact_mod_cast (by omega : 31≤n)
  have lc := log_le_log (by positivity) hc
  rw [log_pow, log_mul (by norm_num) cp.ne', Nat.cast_mul, Nat.cast_ofNat] at lc
  have l4 : log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
    linarith [log_two_lt_d9]
  have lh : log H ≤ (heightThreshold η:ℝ) + 4*n := by
    by_cases small : log c < (heightThreshold η:ℝ)
    · nlinarith [mul_nonneg (sub_nonneg.mpr big) hl]
    have g := rationalABC η ep es a b c ha hb s cop (le_of_not_gt small)
    have posrad : 0 < (radical (a*b*c):ℝ) := by
      by_contra! h
      rw [le_antisymm h (Nat.cast_nonneg _), log_zero] at g
      exact (not_lt_of_ge (mul_nonneg (by linarith) (log_nonneg (by exact_mod_cast
        (by omega : 1 ≤ c))))) g
    have lc' : 2*(n:ℝ)*log H - 2 ≤ log c := by linarith
    have prod := mul_le_mul_of_nonneg_left lc' (show 0 ≤ 1-η by linarith)
    have fit' := mul_le_mul_of_nonneg_right fit hl
    linarith only [cost posrad, prod, g, fit', big, ep, Nat.cast_nonneg (α := ℝ) (heightThreshold η)]
  apply (log_le_log_iff hh (by unfold box; positivity)).mp
  rw [box,Nat.cast_pow,log_pow]
  push_cast
  nlinarith [log_two_gt_d9, mul_nonneg (show 0 ≤ log 2 - 1/2 by linarith [log_two_gt_d9])
    (show 0 ≤ (heightThreshold η:ℝ)+4*n by positivity)]

#print axioms budget
#print axioms cap
end Granville.RationalTriple
