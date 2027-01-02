import Product28
import Height28
import Quality28

noncomputable section
namespace Granville.Envelope
open Real LayerPrimitive ExceptionAudit RationalTriple LucasContact OldBound
open OAI.NumberTheory.ABC

variable {P Q : ℤ} {n m : ℕ} {a b : ℂ} {H : ℝ}

private lemma bulk (hp : Admissible P Q) (hn : 30 < n) (hm : 0 < m)
    (hs : (P:ℂ) = a+b) (hq : (Q:ℂ) = a*b) (ha : ‖a‖ ≤ H) (ab : ‖b‖ ≤ ‖a‖) :
    log ((P^2-4*Q).natAbs) + 2*log (old P Q n (factors n)) ≤
    2*(((n:ℝ)-n.totient)*log H + loss n m) := by
  have nz : a*b ≠ 0 := by rw [← hq]; exact_mod_cast hp.2.1
  obtain ⟨ax,bx⟩ := mul_ne_zero_iff.mp nz
  have z := norm_pos_iff.mpr ax
  have bound := compress hm z bx ab (show 1 < n by omega)
  rw [← old_eq hp (by omega) hs hq bx] at bound
  have disc : ((P^2-4*Q:ℤ):ℂ) = (a-b)^2 := by push_cast; rw [hs,hq]; ring
  have dis : ((P^2-4*Q).natAbs:ℝ) = ‖a-b‖^2 := by rw [← norm_int,disc,norm_pow]
  have dp : 0 < ‖a-b‖ := by
    have u := Int.natAbs_pos.mpr hp.2.2.2.1
    by_contra! bad
    rw [le_antisymm bad (norm_nonneg _),zero_pow (by decide : (2:ℕ) ≠ 0)] at dis
    exact (Nat.ne_of_gt u) (by exact_mod_cast dis)
  have pos : 0 < n := by omega
  have op := Int.natAbs_pos.mpr (hp.2.2.2.2 n pos)
  rw [← Audit28.old_last pos] at op
  have ox : 0 < old P Q n (factors n) := Nat.pos_of_mul_pos_left op
  have lc := log_le_log (by positivity) bound
  rw [log_mul dp.ne' (by positivity),log_exp] at lc
  have c : (n.totient:ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  have hi := mul_le_mul_of_nonneg_left (log_le_log z ha) (sub_nonneg.mpr c)
  rw [dis,log_pow,Nat.cast_ofNat]
  linarith

/-- A simultaneous bound with no abc hypothesis, for any precision m.
The same triple works for all m. -/
theorem margin (hp : Admissible P Q) (hn : 30 < n) (hf : ¬NewPrime P Q n) :
    ∃ (a b c : ℕ) (H : ℝ), 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧ fromLucas P Q n a b c ∧
      (P.natAbs:ℝ) ≤ 2*H ∧ (Q.natAbs:ℝ) ≤ H^2 ∧ log 2 ≤ 2 * log H ∧
      2*(n:ℝ)*log H ≤ log c + 2*log 2 ∧
      ∀ m : ℕ, 0<m →
      ((n.totient:ℝ)-6) * log H ≤
        2*(log c - log (radical (a*b*c))) + loss n m + 6*log 2 ∧
      2*((n.totient:ℝ)-6) * log H + (log c - 2*n*log H) ≤
        4*(log c - log (radical (a*b*c))) + 2*loss n m + 10*log 2 := by
  obtain ⟨u,v,H,hs,hq,h1,hu,hv,hP,hQ,hd,_,_,hc⟩ := arch hp hn
  obtain ⟨a,b,c,pa,pb,s,co,kind,rad,l,r⟩ := sharpBridge28 hp (by omega : 3<n) hf
  have cp : 0 < c := by omega
  have hl := log_le_log (by norm_num) (heightFloor hp hs hq hu hv)
  rw [log_pow,Nat.cast_ofNat] at hl
  have pos : 0 < H := by linarith
  have lc := log_le_log (by positivity) (hc c l r)
  have l4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
  rw [log_pow,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),l4] at lc
  refine ⟨a,b,c,H,pa,pb,s,co,kind,hP,hQ,hl,by linarith only [lc],?_⟩
  intro m hm
  have combined : log ((P^2-4*Q).natAbs) + 2*log (old P Q n (factors n)) ≤
      2*(((n:ℝ)-n.totient)*log H + loss n m) := by
    rcases le_total ‖v‖ ‖u‖ with e|e
    · exact bulk hp hn hm hs hq hu e
    exact bulk hp hn hm (hs.trans (add_comm ..)) (hq.trans (mul_comm ..)) hv e
  have qp := Int.natAbs_pos.mpr hp.2.1
  have dp := Int.natAbs_pos.mpr hp.2.2.2.1
  have op := Int.natAbs_pos.mpr (hp.2.2.2.2 n (by omega))
  rw [← Audit28.old_last (by omega : 0 < n)] at op
  have budget := normalizedLog cp qp dp (Nat.pos_of_mul_pos_left op) rad
  have q := log_le_log (by positivity) hQ
  have d := log_le_log (by positivity) hd
  rw [log_pow,Nat.cast_ofNat] at q
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat,l4] at d
  constructor <;> linarith only [combined,budget,q,d,lc]

#print axioms margin
end Granville.Envelope
