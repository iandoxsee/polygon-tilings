import Cofactor29

noncomputable section
namespace Granville.Cofactor29
open Real LayerPrimitive ExceptionAudit LucasTwist RationalTriple LucasContact OldBound Envelope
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

private lemma price {M c q d o : ℕ} (mp : 0<M) (cp : 0<c) (qp : 0<q)
    (dp : 0<d) (op : 0<o) (cost : M^2 ≤ 64*c^3*q^4*d^3*o^2) :
    2*log M ≤ 3*log c + 4*log q + 3*log d + 2*log o + 6*log 2 := by
  have cast := Nat.cast_le (α := ℝ) |>.mpr cost
  push_cast at cast
  have l := log_le_log (by positivity) cast
  repeat rw [log_mul (by positivity) (by positivity)] at l
  simp only [log_pow,Nat.cast_ofNat] at l
  have ll : log 64 = 6 * log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num,log_pow,Nat.cast_ofNat]
  linarith only [l,ll]

/-- Real estimate for *any* actual trace triple, including when a new prime exists. -/
theorem massMargin (hp : Admissible P Q) (hn : 30 < n) {a b c : ℕ}
    (pa : 0<a) (pb : 0<b) (s : a+b=c) (kind : fromLucas P Q n a b c) :
    ∃ H : ℝ, (P.natAbs:ℝ) ≤ 2*H ∧ (Q.natAbs:ℝ) ≤ H^2 ∧ log 2 ≤ 2 * log H ∧
      2*(n:ℝ)*log H ≤ log c + 2*log 2 ∧
      ∀ m : ℕ, 0<m →
      ((n.totient:ℝ)-6) * log H ≤
        2*(log c - log (mass P Q n)/2) + loss n m + 6*log 2 ∧
      2*((n.totient:ℝ)-6) * log H + (log c - 2*n*log H) ≤
        4*(log c - log (mass P Q n)/2) + 2*loss n m + 10*log 2 := by
  obtain ⟨u,v,H,hs,hq,h1,hu,hv,hP,hQ,hd,_,_,hc⟩ := arch hp hn
  obtain ⟨_,rad,l,r⟩ := triple hp (by omega) pa pb s kind
  have cp : 0 < c := by omega
  have hl := log_le_log (by norm_num) (heightFloor hp hs hq hu hv)
  rw [log_pow,Nat.cast_ofNat] at hl
  have pos : 0 < H := by linarith
  have lc := log_le_log (by positivity) (hc c l r)
  have l4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
  rw [log_pow,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),l4] at lc
  refine ⟨H,hP,hQ,hl,by linarith only [lc],?_⟩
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
  have budget := price (massPos hp (by omega)) cp qp dp (Nat.pos_of_mul_pos_left op) rad
  have q := log_le_log (by positivity) hQ
  have d := log_le_log (by positivity) hd
  rw [log_pow,Nat.cast_ofNat] at q
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat,l4] at d
  constructor <;> linarith only [combined,budget,q,d,lc]

theorem gap (hp : Admissible P Q) (hn : 30 < n) {a b c : ℕ}
    (pa : 0<a) (pb : 0<b) (s : a+b=c) (kind : fromLucas P Q n a b c)
    (wide : 10000 ≤ n ∨ 2 * exp 7 ≤ P.natAbs ∨ exp 7 ^ 2 ≤ Q.natAbs) :
    24*(n:ℝ)*(log c - log (mass P Q n)/2) ≥ n.totient*log c ∧
    24*(log c - log (mass P Q n)/2) ≥ n.totient * log 2 := by
  obtain ⟨H,pr,qr,hl,_,h⟩ := massMargin hp hn pa pb s kind
  have u : 10000 ≤ n ∨ 7 ≤ log H := by
    rcases wide with w|w|w
    · exact Or.inl w
    · exact Or.inr ((le_log_iff_exp_le (by linarith [exp_pos 7])).mpr (by linarith))
    have z := Nat.cast_nonneg (α:=ℝ) P.natAbs
    have p : 0 ≤ H := by linarith
    have t := (sq_le_sq₀ (exp_pos _).le p).mp (w.trans qr)
    exact Or.inr ((le_log_iff_exp_le (lt_of_lt_of_le (exp_pos _) t)).mpr t)
  obtain ⟨i,j⟩ := h (Envelope.scale n) (by unfold Envelope.scale; omega)
  have t := surplus hn hl u
  let G := log c - log (mass P Q n)/2
  have y : (n.totient:ℝ)*log H ≤ 12*G := by unfold G; linarith only [i,t]
  constructor
  · have g : (0:ℝ) ≤ n := by positivity
    have r : (n.totient:ℝ) ≤ n := by exact_mod_cast Nat.totient_le _
    by_cases big : 2*(n:ℝ)*log H ≤ log c
    · have major := mul_le_mul_of_nonneg_right (show (n.totient:ℝ) ≤ 6*n by linarith)
        (sub_nonneg.mpr big)
      have x : (n.totient:ℝ)*log H+3*(log c - 2*n*log H) ≤ 12*G := by
        unfold G
        linarith only [j,t,log_two_gt_d9]
      have v := mul_le_mul_of_nonneg_left x g
      unfold G at v
      linarith only [major,v]
    have l := mul_le_mul_of_nonneg_left (le_of_not_ge big) (Nat.cast_nonneg (α:=ℝ) n.totient)
    have v := mul_le_mul_of_nonneg_left y g
    unfold G at v
    linarith only [l,v]
  · unfold G at y
    linarith only [y,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n.totient)]

theorem joint (hp : Admissible P Q) (hn : 30 < n) (fail : ¬HasWitness P Q n)
    (wide : 10000 ≤ n ∨ 2 * exp 7 ≤ P.natAbs ∨ exp 7 ^ 2 ≤ Q.natAbs) :
    ∃ a b c J : ℕ, 0<a ∧ 0<b ∧ a+b=c ∧ a.Coprime b ∧ fromLucas P Q n a b c ∧
      residual P Q n a b c J ∧ Obstruction n J ∧
      24*(n:ℝ)*(log c - log (radical (a*b*c)) - log J/2) ≥ n.totient*log c ∧
      24*(log c - log (radical (a*b*c)) - log J/2) ≥ n.totient * log 2 := by
  have no : ¬NewPrime P Q n := by
    rintro ⟨p,pr,_,_,d,f,u,v⟩
    exact fail (SimpleWitness.hasWitness ⟨p,Nat.prime_def.mp pr,d,f,u,v⟩)
  obtain ⟨a,b,c,pa,pb,s,co,kind,_⟩ := sharpBridge28 hp (by omega) no
  obtain ⟨J,e,t⟩ := (exactOdd hp (by omega) pa pb s kind).mp fail
  have pos := residualPos hp (by omega) e
  have eq : log c - log (mass P Q n)/2 = log c - log (radical (a*b*c)) - log J/2 := by
    obtain ⟨rp,jp⟩ := pos
    rw [show mass P Q n = _ from e,Nat.cast_mul,Nat.cast_pow,
      log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat]
    ring
  exact ⟨a,b,c,J,pa,pb,s,co,kind,e,t, by rw [← eq];exact gap hp hn pa pb s kind wide⟩
#print axioms massMargin
#print axioms gap
#print axioms joint
end Granville.Cofactor29
