import PriceReview

/- The split and field budget adapt ExplicitSplit and PriceReview.
   A logarithmic weight on the primes allows an exponentially smaller peel. -/
noncomputable section
namespace Granville.Height27
open Real NumberField LucasContact BoxSplit IndexSplit LayerPrimitive ExceptionAudit LucasTwist PriceReview
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded

variable {L : List ℕ} {A T t n k : ℕ}

private def potential (t : ℕ) : List ℕ → ℝ
  | [] => 0
  | p::l => log p * max (1/(p:ℝ) - 1/t) 0 + potential t l

private lemma zeroPot (ht : (0:ℝ) < t) (h : ∀ p ∈ L, t ≤ p) : potential t L = 0 := by
  induction L with
  | nil => rfl
  | cons p l ih =>
    have a := one_div_le_one_div_of_le ht (Nat.cast_le.mpr (h p (by simp)))
    rw [potential,max_eq_right (sub_nonpos.mpr a), ih (fun q hq => h q (by simp [hq]))]
    ring

private lemma prodPos (h : ∀ p ∈ L, LayerPrimitive.Prime p) : (0:ℝ) < prod L := by
  induction L with
  | nil => simp [prod]
  | cons p l ih =>
    rw [prod, Nat.cast_mul]
    exact mul_pos (Nat.cast_pos.mpr (lt_trans (by decide : 0 < 1) (h p (by simp)).1))
      (ih (fun q hq => h q (by simp [hq])))

private lemma step (ht : (0:ℝ) < t) (h : ∀ p ∈ L, LayerPrimitive.Prime p) :
    potential (t+1) L = potential t L + log (prod (L.filter (· ≤ t))) *
      (1/(t:ℝ) - 1/(t+1:ℝ)) := by
  induction L with
  | nil => simp [potential, prod]
  | cons p l ih =>
    have hp : (0:ℝ) < p := Nat.cast_pos.mpr (lt_trans (by decide : 0 < 1) (h p (by simp)).1)
    have hl : ∀ q ∈ l, LayerPrimitive.Prime q := fun q hq => h q (by simp [hq])
    have h1 : (t:ℝ) ≤ t+1 := by linarith
    rw [potential,potential,ih hl,Nat.cast_add,Nat.cast_one]
    by_cases b : p ≤ t
    · have a : (p:ℝ) ≤ t := Nat.cast_le.mpr b
      have pp := prodPos (L := l.filter (· ≤ t)) (fun q hq => hl q (List.mem_filter.mp hq).1)
      rw [max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le hp (a.trans h1))),
        max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le hp a))]
      simp only [List.filter_cons, decide_eq_true_eq, b, ite_true, prod, Nat.cast_mul,
        log_mul hp.ne' pp.ne']
      ring
    · have a : (t:ℝ) + 1 ≤ p := by exact_mod_cast Nat.lt_of_not_ge b
      rw [max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le (ht.trans_le h1) a)),
        max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le ht (h1.trans a)))]
      simp [b]

private lemma four : log 4 ≤ 1.387 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
  linarith only [log_two_lt_d9]

private lemma telescope (ha : (0:ℝ) < A) (at' : A ≤ T)
    (s : L.Pairwise (· < ·)) (h : ∀ p ∈ L, LayerPrimitive.Prime p)
    (lo : ∀ p ∈ L, A ≤ p) :
    potential T L ≤ 1.387 * (log T - log A) := by
  induction T,at' using Nat.le_induction with
  | base => rw [zeroPot ha lo]; simp
  | succ t at' ih =>
    have ht := ha.trans_le (Nat.cast_le.mpr at')
    let l := L.filter (· ≤ t)
    have sl : l.Pairwise (· < ·) := List.pairwise_filter.mpr (s.imp (fun r _ _ => r))
    have hl : ∀ q ∈ l, LayerPrimitive.Prime q := fun q hq => h q (List.mem_filter.mp hq).1
    have d : prod l ∣ primorial t := by
      refine support_dvd sl fun q hq => ⟨hl q hq, ?_⟩
      exact (Nat.prime_def.mpr (hl q hq)).dvd_primorial_iff.mpr
        (of_decide_eq_true (List.mem_filter.mp hq).2)
    have pl := log_le_log (prodPos hl)
      (Nat.cast_le.mpr ((Nat.le_of_dvd (primorial_pos t) d).trans (primorial_le_four_pow t)))
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at pl
    have p := pl.trans (mul_le_mul_of_nonneg_left four ht.le)
    have h1 : (t:ℝ) ≤ t+1 := by linarith
    have d1 := sub_nonneg.mpr (one_div_le_one_div_of_le ht h1)
    have d2 : (t:ℝ)*(1/t - 1/(t+1)) ≤ log (t+1:ℝ)-log t := by
      have b := log_le_sub_one_of_pos (div_pos ht (ht.trans_le h1))
      rw [log_div ht.ne' (ht.trans_le h1).ne'] at b
      rw [mul_sub,mul_one_div,mul_one_div,div_self ht.ne']
      linarith only [b]
    rw [step ht h,Nat.cast_add,Nat.cast_one]
    dsimp [l] at p
    linarith only [ih,d2,mul_le_mul_of_nonneg_right p d1]

private lemma recover (ha : (0:ℝ) < A) (k T : ℕ)
    (h : ∀ p ∈ L, LayerPrimitive.Prime p) (lo : ∀ p ∈ L, A ≤ p) :
    log A * (((L.map (fun p => k/p)).sum:ℕ):ℝ) ≤
      k * (potential T L + log (prod L) / T) := by
  induction L with
  | nil => simp [prod,potential]
  | cons p l ih =>
    have hp := (h p (by simp)).1
    have pa : (A:ℝ) ≤ p := Nat.cast_le.mpr (lo p (by simp))
    have pp := ha.trans_le pa
    have lp : 0 ≤ log p := log_nonneg (Nat.one_le_cast.mpr hp.le)
    have hl : ∀ q ∈ l, LayerPrimitive.Prime q := fun q hq => h q (by simp [hq])
    specialize ih hl (fun q hq => lo q (by simp [hq]))
    have div : ((k/p:ℕ):ℝ) ≤ (k:ℝ)*(1/p) := by
      rw [mul_one_div,le_div_iff₀ pp]
      exact_mod_cast Nat.div_mul_le_self k p
    have a := (mul_le_mul_of_nonneg_right (log_le_log ha pa) (Nat.cast_nonneg (k/p))).trans
      (mul_le_mul_of_nonneg_left div lp)
    have b := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_left (1/(p:ℝ)-1/T) 0) lp) (Nat.cast_nonneg k)
    rw [List.map_cons,List.sum_cons,Nat.cast_add,potential,prod,Nat.cast_mul,
      log_mul pp.ne' (prodPos hl).ne']
    simp only [div_eq_mul_inv] at ih a b ⊢
    linarith only [ih,a,b]

theorem primeTail (ha : (0:ℝ) < A) (at' : A ≤ T)
    (s : L.Pairwise (· < ·)) (h : ∀ p ∈ L, LayerPrimitive.Prime p)
    (lo : ∀ p ∈ L, A ≤ p) (k : ℕ) (hi : log (prod L) ≤ T) :
    log A * (((L.map (fun p => k/p)).sum:ℕ):ℝ) ≤
      k * (1.387 * (log T - log A) + 1) :=
  (recover ha k T h lo).trans (mul_le_mul_of_nonneg_left
    (add_le_add (telescope ha at' s h lo)
      ((div_le_one (ha.trans_le (Nat.cast_le.mpr at'))).mpr hi)) (Nat.cast_nonneg k))

private theorem peel (hn : 0 < n) (t : ℕ) :
    ∃ m k L, Parts n m k L ∧ m ≤ 4^t ∧ t^L.length ≤ k ∧ L.Pairwise (· < ·) ∧ prod L ∣ k ∧ ∀ p ∈ L, t ≤ p := by
  obtain ⟨a,sa,ha,da⟩ := support n hn
  obtain ⟨l,L,rfl,hl,hr⟩ := cut a t
  specialize hr sa
  rw [prod_append] at da
  obtain ⟨w,hw⟩ := da
  rw [Nat.mul_assoc] at hw
  let k := prod L * w
  let m := prod l
  have eq : n = m*k := hw
  have pos : 0 < k := Nat.pos_of_dvd_of_pos ⟨m,by rw [eq,Nat.mul_comm]⟩ hn
  have posm : 0 < m := Nat.pos_of_dvd_of_pos ⟨k,eq⟩ hn
  have dk : prod L ∣ k := Nat.dvd_mul_right _ _
  have ap : ∀ p ∈ l, LayerPrimitive.Prime p := fun p hp =>
    ((ha p).mp (List.mem_append.mpr (.inl hp))).1
  have lp : ∀ p ∈ L, LayerPrimitive.Prime p := fun p hp =>
    ((ha p).mp (List.mem_append.mpr (.inr hp))).1
  refine ⟨m,k,L,⟨eq,posm,pos,?_⟩,?_, (lower hr).trans (Nat.le_of_dvd pos dk),(List.pairwise_append.mp sa).2.1,dk,hr⟩
  · intro p
    constructor
    · intro hp
      refine ⟨lp p hp,Nat.dvd_trans (mem_dvd hp) dk,?_⟩
      intro d
      exact (hl p (prime_mem (lp p hp) ap d)).not_ge (hr p hp)
    · rintro ⟨pr,d,nd⟩
      have inlist := (ha p).mpr ⟨pr,Nat.dvd_trans d ⟨m,by rw [eq,Nat.mul_comm]⟩⟩
      exact (List.mem_append.mp inlist).resolve_left (fun hh => nd (mem_dvd hh))
  · apply le_trans _ (primorial_le_four_pow t)
    apply Nat.le_of_dvd (primorial_pos t)
    refine support_dvd (List.pairwise_append.mp sa).1 fun p h => ⟨ap p h, ?_⟩
    exact (Nat.prime_def.mpr (ap p h)).dvd_primorial_iff.mpr (hl p h).le

private theorem leastLog (s : ℕ) : (s:ℝ)^300 ≤ log (leastDigits s) := by
  rw [leastDigits, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp (Nat.le_ceil _)

private theorem leastLarge : 10^12 ≤ (leastS:ℝ) := by
  have h : (10:ℝ)^12 ≤ exp 4000 := by
    rw [← log_le_iff_le_exp (by norm_num), log_pow, Nat.cast_ofNat]
    linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 10)]
  exact h.trans (Nat.le_ceil _)

private theorem digitsLarge : 10^12 ≤ log (base:ℝ) := by
  have h : 1 ≤ (leastS:ℝ) := by linarith only [leastLarge]
  exact (leastLarge.trans (le_self_pow₀ h (by decide : 300 ≠ 0))).trans (leastLog leastS)

variable {b : ℕ}

set_option maxHeartbeats 1000000 in
private theorem isolate (hb : 10^12 ≤ log b)
    (large : 1000*(b:ℝ)^10000 + 2*(b:ℝ)^7000 ≤ log n)
    (small : n < upperIndex b) :
    (10:ℝ) ≤ b ∧ 75*(b:ℝ)^100 ≤ log n ∧ 3 < n ∧
    ∃ m k L, Parts n m k L ∧
      log m ≤ 0.000001 * log n ∧
      1000*(b:ℝ)^10000 ≤ log ((k:ℝ)/3) ∧
      (((L.map (fun p => k/p)).sum : ℕ) : ℝ) + 6 ≤ 0.596*k ∧
      2*log (2*n:ℝ) + (L.length+3:ℝ)*log 2 ≤ (k:ℝ)/400 := by
  have bu := hb.trans (log_le_self (Nat.cast_nonneg _))
  have ten : (10:ℝ) ≤ b := by linarith only [bu]
  have b1 : (1:ℝ) ≤ b := by linarith only [ten]
  have bp : (0:ℝ) < b := by linarith only [b1]
  let t := b^7000
  let T := 1001*b^10000
  have tc : (t:ℝ) = (b:ℝ)^7000 := Nat.cast_pow _ _
  have tp : (0:ℝ) < t := by rw [tc]; positivity
  have tg := bu.trans (le_self_pow₀ b1 (by decide : 7000 ≠ 0))
  have ratio : 10^12 * (b:ℝ)^7000 ≤ (b:ℝ)^10000 := by
    rw [show 10000 = 3000 + 7000 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right
      (bu.trans (le_self_pow₀ b1 (by decide : 3000 ≠ 0))) (by positivity)
  have slack : 75*(b:ℝ)^100 ≤ log n := by
    have le : (b:ℝ)^100 ≤ (b:ℝ)^7000 := pow_le_pow_right₀ b1 (by decide)
    linarith only [tg,le,ratio,large]
  have hn : 10^12 ≤ log n := by linarith only [tg,ratio,large]
  have n3 : 3 < n := by
    have : (3:ℝ) < n := by linarith only [hn, log_le_self (Nat.cast_nonneg n)]
    exact_mod_cast this
  have bound : log n ≤ T := by
    have np : (0:ℝ) < n := Nat.cast_pos.mpr (lt_trans (by decide : 0 < 3) n3)
    have u := log_le_log np (Nat.cast_le.mpr small.le)
    rw [upperIndex, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_pow] at u
    dsimp [T]
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    have nn := pow_nonneg bp.le 10000
    linarith only [u,nn,mul_le_mul_of_nonneg_left log_two_lt_d9.le nn]
  have lt : 10000000000 ≤ log t := by
    rw [tc, log_pow,Nat.cast_ofNat]
    linarith only [hb]
  obtain ⟨m,k,L,w,hm,hk,s,d,hl⟩ := peel (lt_trans (by decide : 0 < 3) n3) t
  have kp : (0:ℝ) < k := by exact_mod_cast w.posK
  have mp : (0:ℝ) < m := by exact_mod_cast w.posM
  have eq : log n = log m + log k := by rw [w.eq, Nat.cast_mul, log_mul mp.ne' kp.ne']
  have mb : log m ≤ 1.387*(b:ℝ)^7000 := by
    have h := log_le_log mp (Nat.cast_le.mpr hm)
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at h
    linarith only [h, mul_le_mul_of_nonneg_left four tp.le,tc]
  have sm : log m ≤ 0.000001 * log n := by linarith only [mb,ratio,tg,large]
  have kl : log k ≤ log n := by linarith only [eq, log_nonneg (Nat.one_le_cast.mpr w.posM)]
  have enough : 5000 * log n ≤ k := by
    have h := log_le_self (div_nonneg kp.le (by norm_num : (0:ℝ) ≤ 10000))
    rw [log_div kp.ne' (by norm_num)] at h
    linarith only [hn, eq, sm, h, log_le_self (by norm_num : (0:ℝ) ≤ 10000)]
  have sz : 10000000000 * (L.length : ℝ) ≤ log n := by
    have h := log_le_log (show (0:ℝ) < (↑(t^L.length) : ℝ) by
      rw [Nat.cast_pow]; positivity) (Nat.cast_le.mpr hk)
    rw [Nat.cast_pow, log_pow] at h
    linarith only [h, kl, mul_le_mul_of_nonneg_left lt (Nat.cast_nonneg L.length)]
  refine ⟨ten,slack,n3,m,k,L,w,sm,?_,?_,?_⟩
  · rw [log_div kp.ne' (by norm_num)]
    linarith only [large,mb,tg,eq,log_le_self (by norm_num : (0:ℝ) ≤ 3)]
  · have pr : ∀ p ∈ L, LayerPrimitive.Prime p := fun p hp => ((w.mem p).mp hp).1
    have hi := (log_le_log (prodPos pr) (Nat.cast_le.mpr
      (Nat.le_of_dvd w.posK d))).trans (kl.trans bound)
    have a : t ≤ T := (pow_le_pow_right₀ (Nat.one_le_cast.mp b1)
      (by decide : 7000 ≤ 10000)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 1001))
    have r := primeTail tp a s pr hl k hi
    have c : 1.387*(log T-log t) + 1 ≤ 0.595*log t := by
      dsimp [T]
      rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
        log_mul (by norm_num) (by positivity),tc,log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat]
      linarith only [hb,log_le_self (by norm_num : (0:ℝ) ≤ 1001)]
    have q : (((L.map (fun p => k/p)).sum : ℕ) : ℝ) ≤ 0.595*k := by
      apply le_of_mul_le_mul_left _ (show 0 < log t by linarith only [lt])
      linarith only [r,mul_le_mul_of_nonneg_left c kp.le]
    linarith only [q,enough,hn]
  · rw [log_mul (by norm_num) (by exact_mod_cast (ne_of_gt (lt_trans (by decide : 0 < 3) n3)))]
    have b := log_le_self (by norm_num : (0:ℝ) ≤ 2)
    linarith only [sz, enough, hn, b, mul_le_mul_of_nonneg_left b (Nat.cast_nonneg L.length)]

set_option maxHeartbeats 1300000 in
theorem logTail {P Q : ℤ} (hp : Admissible P Q) (eb : b = base)
    (large : 1000*(b:ℝ)^10000 + 2*(b:ℝ)^7000 ≤ log n) : NewPrime P Q n := by
  by_cases high : upperIndex b ≤ n
  · exact PriceReview.sharpTail P Q hp n (eb ▸ high)
  have hb : 10^12 ≤ log b := eb.symm ▸ digitsLarge
  obtain ⟨ten,slack,n3,m,k,L,w,sm,big,old,cost⟩ := isolate hb large (lt_of_not_ge high)
  obtain ⟨K,i,j,a,span⟩ := with_span P Q hp m w.posM
  have budget := field_budget_log ten slack w.eq w.posM w.posK sm
    (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))
    (show (Module.finrank ℚ K:ℝ) ≤ 2*m by exact_mod_cast a.degree) a.hsmall
  have kp : (0:ℝ) < k := by exact_mod_cast w.posK
  have ph : 0 < ht a.g := by linarith only [a.hsmall]
  apply lowerHeight a hp n3 w span
  · rw [← eb]
    refine big.trans (log_le_log (by positivity) ?_)
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left a.hsmall kp.le
  · rw [← eb]
    exact budget
  · linarith only [cost, mul_le_mul_of_nonneg_right old ph.le,
      mul_le_mul_of_nonneg_left a.hsmall kp.le, mul_pos kp ph]

def threshold (b : ℕ) := ⌈exp (1000*(b:ℝ)^10000 + 2*(b:ℝ)^7000)⌉₊

theorem oddTail (P Q : ℤ) (hp : Admissible P Q) (n : ℕ)
    (high : threshold base ≤ n) : HasWitness P Q n := by
  have h := Nat.ceil_le.mp high
  exact newOdd (logTail hp rfl ((le_log_iff_exp_le ((exp_pos _).trans_le h)).mpr h))

#print axioms primeTail
#print axioms logTail
#print axioms oddTail

theorem gain (hb : 10^12 ≤ log b) :
    exp (0.21*(b:ℝ)^10000) * threshold b ≤ (upperIndex b:ℝ) := by
  have bu := hb.trans (log_le_self (Nat.cast_nonneg _))
  have b1 : (1:ℝ) ≤ b := by linarith only [bu]
  have tg := bu.trans (le_self_pow₀ b1 (by decide : 7000 ≠ 0))
  have ratio : 10^12 * (b:ℝ)^7000 ≤ (b:ℝ)^10000 := by
    rw [show 10000 = 3000 + 7000 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right
      (bu.trans (le_self_pow₀ b1 (by decide : 3000 ≠ 0))) (by positivity)
  let h := 1000*(b:ℝ)^10000 + 2*(b:ℝ)^7000
  have u : (threshold b:ℝ) ≤ exp h * 2 := by
    have pos : 0 ≤ h := by unfold h; positivity
    have a : (threshold b:ℝ) ≤ exp h + 1 := (Nat.ceil_lt_add_one (exp_pos h).le).le
    linarith only [a,one_le_exp_iff.mpr pos]
  refine (mul_le_mul_of_nonneg_left u (exp_pos _).le).trans ?_
  rw [← log_le_log_iff (by positivity) (by unfold upperIndex; positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by norm_num),
    log_exp,log_exp,upperIndex,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_pow]
  dsimp [h]
  linarith only [tg,ratio,log_two_lt_d9,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 10000)]

theorem gainBase :
    exp (0.21*(base:ℝ)^10000) * threshold base ≤ (upperIndex base:ℝ) :=
  gain digitsLarge

#print axioms gainBase
end Granville.Height27
