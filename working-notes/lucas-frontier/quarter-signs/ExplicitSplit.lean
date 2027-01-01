import EffectiveLucas
import Mathlib.NumberTheory.Primorial

noncomputable section
namespace Granville
open Real NumberField LucasContact BoxSplit IndexSplit LayerPrimitive
open OAI.NumberTheory.Lucas OAI.NumberTheory.Vojta.Unbounded

variable {n : ℕ}

private lemma log_floor {s : ℕ} (hs : 10^12 ≤ (s:ℝ))
    (h : horizon (digits s) ≤ n) :
    10^12 ≤ log n ∧ 10^11 ≤ log (log n) := by
  have h1 : 1 ≤ (s:ℝ) := by linarith
  have ls : 10^12 ≤ log (digits s) := by
    rw [digits, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have large := hs.trans (le_self_pow₀ h1 (by decide : 300 ≠ 0))
    linarith only [large, mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 300)]
  have bs : (10:ℝ)^12 ≤ digits s := ls.trans (log_le_self (by positivity))
  have bk : (digits s:ℝ) ≤ log n := by
    have hn := log_le_log (show (0:ℝ) < horizon (digits s) by unfold horizon; positivity)
      (Nat.cast_le.mpr h)
    rw [horizon, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_pow] at hn
    have hb := le_self_pow₀ (show (1:ℝ) ≤ digits s by linarith only [bs])
      (by decide : 10000 ≠ 0)
    linarith only [bs, hn, hb, mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) (digits s)) 10000)]
  exact ⟨bs.trans bk, (by norm_num : (10:ℝ)^11 ≤ 10^12).trans
    (ls.trans (log_le_log (by linarith only [bs]) bk))⟩

private theorem peel (hn : 0 < n) (t : ℕ) :
    ∃ m k L, Parts n m k L ∧ m ≤ 4^t ∧ t^L.length ≤ k ∧ ∀ p ∈ L, t ≤ p := by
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
  refine ⟨m,k,L,⟨eq,posm,pos,?_⟩,?_, (lower hr).trans (Nat.le_of_dvd pos dk),hr⟩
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

theorem peel_at_logs (hn : 10^12 ≤ log n) (hhn : 10^11 ≤ log (log n)) :
    3 < n ∧ ∃ m k L, Parts n m k L ∧
      log m ≤ 0.000001 * log n ∧
      0.99 * log n ≤ log ((k:ℝ)/3) ∧
      (((L.map (fun p => k/p)).sum : ℕ) : ℝ) + 6 ≤ 0.02*k ∧
      2*log (2*n:ℝ) + (L.length+3:ℝ)*log 2 ≤ (k:ℝ)/300 := by
  have n3 : 3 < n := by
    have : (3:ℝ) < n := by linarith only [hn, log_le_self (Nat.cast_nonneg n)]
    exact_mod_cast this
  let t := ⌈log n / 100000000⌉₊
  have pos : 0 < log n := by linarith only [hn]
  have lo : log n / 100000000 ≤ t := Nat.le_ceil _
  have hi : (t:ℝ) ≤ log n / 100000000 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have lt : 10000000000 ≤ log t := by
    have h := log_le_log (by positivity) lo
    rw [log_div pos.ne' (by norm_num)] at h
    linarith only [hhn, h, log_le_self (by norm_num : (0:ℝ) ≤ 100000000)]
  have tp : (0:ℝ) < t := by linarith only [lo, pos]
  obtain ⟨m,k,L,w,hm,hk,hl⟩ := peel (lt_trans (by decide : 0 < 3) n3) t
  have kp : (0:ℝ) < k := by exact_mod_cast w.posK
  have mp : (0:ℝ) < m := by exact_mod_cast w.posM
  have eq : log n = log m + log k := by rw [w.eq, Nat.cast_mul, log_mul mp.ne' kp.ne']
  have sm : log m ≤ 0.000001 * log n := by
    have h := log_le_log mp (Nat.cast_le.mpr hm)
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at h
    linarith only [h, hn, hi, mul_le_mul_of_nonneg_left
      (log_le_self (by norm_num : (0:ℝ) ≤ 4)) tp.le]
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
  refine ⟨n3,m,k,L,w,sm,?_,?_,?_⟩
  · rw [log_div kp.ne' (by norm_num)]
    linarith only [eq, sm, hn, log_le_self (by norm_num : (0:ℝ) ≤ 3)]
  · have r : 100 * L.length ≤ t := by
      have a : (100:ℝ) * L.length ≤ t := by linarith only [sz,lo]
      exact_mod_cast a
    have q := reciprocal (t := 100) k (fun j hj => r.trans (hl j hj))
    have b : (100:ℝ)* ((L.map (fun j => k/j)).sum : ℕ) ≤ k := by exact_mod_cast q
    linarith only [b, enough, hn]
  · rw [log_mul (by norm_num) (by exact_mod_cast (ne_of_gt (lt_trans (by decide : 0 < 3) n3)))]
    have b := log_le_self (by norm_num : (0:ℝ) ≤ 2)
    linarith only [sz, enough, hn, b, mul_le_mul_of_nonneg_left b (Nat.cast_nonneg L.length)]

theorem peel_bounds (large : horizon (digits (2^5800)) ≤ n) :
    3 < n ∧ ∃ m k L, Parts n m k L ∧
      log m ≤ 0.000001 * log n ∧
      0.99 * log n ≤ log ((k:ℝ)/3) ∧
      (((L.map (fun p => k/p)).sum : ℕ) : ℝ) + 6 ≤ 0.02*k ∧
      2*log (2*n:ℝ) + (L.length+3:ℝ)*log 2 ≤ (k:ℝ)/300 := by
  have hs : 10^12 ≤ ((2^5800 : ℕ) : ℝ) := by
    exact_mod_cast (by decide : 10^12 ≤ 2^40).trans
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by decide : 40 ≤ 5800))
  obtain ⟨hn,hhn⟩ := log_floor hs large
  exact peel_at_logs hn hhn

#print axioms peel_at_logs

/-- The sole open construction assumption for this Lucas endpoint.
    Its fields are concrete arithmetic labels, height bounds and transport. -/
def BuildLucas : Prop :=
  ∀ (P Q : ℤ), Admissible P Q → ∀ n : ℕ, horizon (digits (2^5800)) ≤ n →
    ∀ m k : ℕ, n = m*k → 0 < m → 0 < k → log m ≤ 0.000001 * log n →
    ∀ (F : Type) [Field F] [NumberField F] (a : FieldData P Q m F),
    ⊤ ≤ Submodule.span ℚ (Set.range (products (a.a:F) a.z m)) →
    ∀ p : Setup, p.H = k * ht a.g → p.s = 2^5800 →
      p.k = digits (2^5800) → p.eps = 1/100 →
      ∃ c : p.par.Code, Nonempty (Inputs p c (a.twisted k) (localRad (a.twisted k)))

theorem effectiveTail (build : BuildLucas) (P Q : ℤ) (hp : Admissible P Q)
    (n : ℕ) (hn : horizon (digits (2^5800)) ≤ n) : NewPrime P Q n := by
  obtain ⟨lo,m,k,L,w,sm,len,old,loss⟩ := peel_bounds hn
  obtain ⟨F,_,_,a,h⟩ := with_span P Q hp m w.posM
  exact a.effectiveLucas hp lo hn w len old loss
    (build P Q hp n hn m k w.eq w.posM w.posK sm F a h)

#print axioms peel_bounds
#print axioms effectiveTail
end Granville
