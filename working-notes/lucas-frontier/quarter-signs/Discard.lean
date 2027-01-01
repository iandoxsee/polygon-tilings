import LucasEndpoint
import BoxSplit

open NumberField Real BoxSplit LucasContact
noncomputable section
namespace Granville

variable {F : Type} [Field F] [NumberField F]
variable {n m k : ℕ} {P Q : ℤ} {L : List ℕ}

def omitQ (Q : ℤ) (n : ℕ) : ℤ := 2*n*Q

lemma omit_nz (hp : Admissible P Q) (hn : 0 < n) : omitQ Q n ≠ 0 :=
  mul_ne_zero (by positivity) hp.2.1

namespace FieldData
variable (a : FieldData P Q m F)

lemma M_eq (hp : Admissible P Q) (v : InfinitePlace F) :
    max (v (a.a:F)) (v (a.b:F)) = exp (ht a.g) := by
  have hb := right_ne_zero_of_mul
    (a.prod ▸ (show (Q:F) ≠ 0 by exact_mod_cast hp.2.1) : (a.a:F)*(a.b:F) ≠ 0)
  have hg : a.g = (a.a:F)/a.b := (eq_div_iff hb).mpr a.ratio.symm
  rw [hg,root_height hp.2.2.1 hb a.sum a.prod v,exp_log]
  exact (show 0 < v (a.b:F) from v.val.pos hb).trans_le (le_max_right _ _)

lemma coeff (hp : Admissible P Q) :
    |(P:ℝ)| ≤ 2*exp (ht a.g) ∧ |(Q:ℝ)| ≤ exp (ht a.g)^2 := by
  let v := Classical.arbitrary (InfinitePlace F)
  have ha := (le_max_left _ _).trans_eq (a.M_eq hp v)
  have hb := (le_max_right _ _).trans_eq (a.M_eq hp v)
  rw [← Int.norm_eq_abs, ← Int.norm_eq_abs, ← v.map_intCast P, ← v.map_intCast Q,
    a.sum, a.prod, map_mul, sq]
  exact ⟨(show v ((a.a:F)+a.b) ≤ v (a.a:F)+v (a.b:F) from v.val.add_le _ _).trans
    (by linarith), mul_le_mul ha hb (apply_nonneg _ _) (exp_pos _).le⟩

lemma omit_height (hp : Admissible P Q) (hn : 0 < n) :
    ht (omitQ Q n : F) ≤ log (2*n:ℝ) + 2*ht a.g := by
  have hnz := omit_nz hp hn
  rw [int_ht _ hnz]
  have h : |(omitQ Q n:ℝ)| ≤ (2*n:ℝ)*exp (ht a.g)^2 := by
    unfold omitQ
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*n)]
    exact mul_le_mul_of_nonneg_left (a.coeff hp).2 (by positivity)
  apply (log_le_log (abs_pos.mpr (by exact_mod_cast hnz)) h).trans
  rw [log_mul (by positivity) (by positivity), log_pow, log_exp, Nat.cast_ofNat]

include a in
lemma disc_contact (v : SpecF F) (n : ℕ)
    (u : av v (omitQ Q n : F) = 1) (d : av v (badNumber P Q n : F) ≠ 1) :
    av v (1-a.g) < 1 := by
  have e : av v (a.b:F) = 1 := by
    have h := u
    unfold omitQ at h
    rw [Int.cast_mul, map_mul, a.prod, map_mul] at h
    have l : av v ((2*(n:ℤ) : ℤ):F) * av v (a.a:F) ≤ 1 :=
      mul_le_one₀ (av_int v _) (apply_nonneg _ _) (FinitePlace.norm_le_one F v a.a)
    rw [← mul_assoc] at h
    exact le_antisymm (FinitePlace.norm_le_one F v a.b)
      (h.symm.le.trans (mul_le_of_le_one_left (apply_nonneg _ _) l))
  have h := lt_of_le_of_ne (av_int v _) d
  have eq : ((badNumber P Q n:ℤ):F) = (omitQ Q n:F)*((1-a.g)*(a.b:F))^2 := by
    change (((omitQ Q n)*(P^2-4*Q) : ℤ):F) = _
    rw [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,a.sum,a.prod,a.ratio]
    ring
  rw [eq,map_mul,u,one_mul,map_pow,map_mul,e,mul_one] at h
  exact lt_of_not_ge (fun b => h.not_ge (one_le_pow₀ b))

lemma rejects (hp : Admissible P Q) (hn : 0 < n) (v : SpecF F)
    (bad : av v (badNumber P Q n : F) ≠ 1) :
    W v ≤ localMass (omitQ Q n : F) (av v) + localMass (1-a.g) (av v) := by
  have nn (y : F) : 0 ≤ localMass y (av v) := div_nonneg posLog_nonneg (by positivity)
  by_cases u : av v (omitQ Q n:F) = 1
  · have nz : 1-a.g ≠ 0 := sub_ne_zero.mpr (by simpa using (a.notRoot 1 (by decide)).symm)
    exact le_add_of_nonneg_of_le (nn _) (one_unit v nz (a.disc_contact v n u bad))
  · have nz : (omitQ Q n:F) ≠ 0 := by exact_mod_cast omit_nz hp hn
    exact le_add_of_le_of_nonneg (one_unit v nz (lt_of_le_of_ne (av_int v _) u)) (nn _)

def extra (k : ℕ) (f : ℕ → ℕ) (w : FinitePlace F) (L : List ℕ) : ℝ :=
  (L.map (fun p => localMass (1-a.g^(k/p)/a.z^(f p)) w)).sum

lemma positive (x : F) (w : FinitePlace F) : 0 ≤ localMass x w :=
  div_nonneg posLog_nonneg (by positivity)

lemma extra_pos (k : ℕ) (f : ℕ → ℕ) (w : FinitePlace F) (L : List ℕ) :
    0 ≤ a.extra k f w L := by
  induction L with
  | nil => exact le_rfl
  | cons p l ih => exact add_nonneg (positive _ _) ih

lemma extra_mem (k : ℕ) (f : ℕ → ℕ) (w : FinitePlace F) (p : ℕ) (h : p ∈ L) :
    localMass (1-a.g^(k/p)/a.z^(f p)) w ≤ a.extra k f w L := by
  induction L with
  | nil => simp at h
  | cons q l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_add_of_nonneg_right (a.extra_pos k f w l)
    · exact le_add_of_nonneg_of_le (positive _ _) (ih h)

lemma extra_total (hm : 0 < m) (k : ℕ) (f : ℕ → ℕ) (T : Finset (FinitePlace F)) (L : List ℕ) :
    ∑ w ∈ T, a.extra k f w L ≤ ((L.map (fun p => k/p)).sum : ℕ) * ht a.g + L.length * log 2 := by
  induction L with
  | nil => simp [extra]
  | cons p l ih =>
    have hz : (a.z^(f p))^m = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,a.zpow,one_pow]
    have h := sub_twist a.g _ hm hz (k/p) T
    simp only [extra,List.map_cons,List.sum_cons,Finset.sum_add_distrib,Nat.cast_add,
      List.length_cons,Nat.cast_one] at ih ⊢
    linarith

lemma good_at (s : Parts n m k L) (fail : ¬SimpleWitness P Q n)
    (f : ℕ → ℕ) (inv : ∀ p ∈ L, ∃ t, p*f p = 1+m*t) (v : SpecF F)
    (unit : av v (badNumber P Q n:F) = 1) :
    2 * part (a.g^k/a.z) (av v) ≤ localMass (1-a.g^k/a.z) (av v) + a.extra k f (av v) L := by
  classical
  have nd : ¬ (ell v:ℤ) ∣ badNumber P Q n := fun d => ((contract v _).mpr d).ne unit
  have hq : ¬ (ell v:ℤ) ∣ Q :=
    fun d => nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
  have hd : ¬ (ell v:ℤ) ∣ P^2-4*Q := fun d => nd (dvd_mul_of_dvd_right d _)
  have free : ¬ ell v ∣ m := by
    intro d
    have t : (ell v:ℤ) ∣ (n:ℤ) := by exact_mod_cast (s.eq.symm ▸ dvd_mul_of_dvd_left d k : ell v ∣ n)
    exact nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right t _) _) _)
  have e : av v (a.g^k/a.z) = 1 := by
    rw [map_div₀,map_pow,a.unit_g v hq,a.unit_z v s.posM,one_pow,div_one]
  unfold part
  split
  · rw [mul_zero]; exact add_nonneg (positive _ _) (a.extra_pos ..)
  rename_i hc
  have hlt : av v (1-a.g^k/a.z) < 1 := by
    apply lt_of_le_of_ne _ (fun h => hc ⟨e,h⟩)
    rw [sub_eq_add_neg]
    exact le_trans (FinitePlace.add_le _ _ _) (by rw [map_one, map_neg_eq_map, e, max_self])
  obtain ⟨r,hw,hm,hr⟩ := a.valid v s.posM s.posK free hq hd hlt
  rw [show (av v).maximalIdeal = v from FinitePlace.maximalIdeal_mk _]
  by_cases h1 : r.mult = 1
  · have c := r.contact h1
    have old : r.d ≠ k*m := by
      intro he
      rw [he] at c
      apply fail
      rw [s.eq,Nat.mul_comm]
      exact c.primitive
    obtain ⟨p,pr,pk,pm,loss⟩ := CyclotomicOrderSieve.oldOrder s.posM s.posK c.order old
    have mem := (s.mem p).mpr ⟨pr,pk,pm⟩
    obtain ⟨t,ht⟩ := inv p mem
    have h := r.major pk ht
    have ch : r.charge p = 1 := by simp [Row.charge,loss,Row.simple,h1,hw]
    rw [ch] at h
    have maj := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) (W_nonneg v)
    have hh := maj.trans ((hr p (f p) pk).trans (a.extra_mem k f _ p mem))
    rw [h1,Nat.cast_one] at hm
    rw [Nat.cast_one] at hh
    linarith
  have h2 : (2:ℝ) ≤ r.mult := by exact_mod_cast (by have := r.pos; omega : 2 ≤ r.mult)
  exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_right h2 (W_nonneg v)).trans hm)
    (a.extra_pos ..)

lemma raw_rad (hp : Admissible P Q) (s : Parts n m k L) (fail : ¬SimpleWitness P Q n) :
    2 * rad (a.g^k/a.z) ≤ ((k:ℝ)+((L.map (fun p => k/p)).sum : ℕ)+6)*ht a.g +
      2*log (2*n:ℝ) + (L.length+3:ℝ)*log 2 := by
  classical
  have hn : 0 < n := s.eq.symm ▸ Nat.mul_pos s.posM s.posK
  have invs (p : ℕ) : ∃ i : ℕ, p ∈ L → ∃ t, p*i = 1+m*t := by
    by_cases h : p ∈ L
    · obtain ⟨pr,_,pm⟩ := (s.mem p).mp h
      obtain ⟨i,t,ht,_⟩ := invPrime s.posM pr pm
      exact ⟨i,fun _ => ⟨t,ht⟩⟩
    exact ⟨0,fun d => (h d).elim⟩
  choose f hf using invs
  have point (w : FinitePlace F) : 2 * part (a.g^k/a.z) w ≤
      localMass (1-a.g^k/a.z) w + a.extra k f w L +
      2*(localMass (omitQ Q n:F) w + localMass (1-a.g) w) := by
    by_cases good : av w.maximalIdeal (badNumber P Q n:F) = 1
    · exact le_add_of_le_of_nonneg (by simpa [av] using a.good_at s fail f hf w.maximalIdeal good)
        (mul_nonneg (by norm_num) (add_nonneg (positive _ _) (positive _ _)))
    have j := a.rejects hp hn w.maximalIdeal good
    simp only [av,FinitePlace.mk_maximalIdeal] at j
    apply le_add_of_nonneg_of_le (add_nonneg (positive _ _) (a.extra_pos ..))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold part
    split
    · exact add_nonneg (positive _ _) (positive _ _)
    exact j
  obtain ⟨T,hT⟩ := rad_sum (a.g^k/a.z)
  rw [hT]
  have pt := Finset.sum_le_sum (s := T) (fun w _ => point w)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at pt
  have h1 := sub_twist a.g _ s.posM a.zpow k T
  have h2 := a.extra_total s.posM k f T L
  have h3 := (selected (omitQ Q n : F) T).trans (a.omit_height hp hn)
  have h4 := (selected (1-a.g) T).trans (ht_sub _)
  linarith only [pt,h1,h2,h3,h4]

lemma box_rad (hp : Admissible P Q) (s : Gap n m k L) (fail : ¬SimpleWitness P Q n) :
    2 * rad (a.g^k/a.z) ≤ (2*k-5:ℝ)*ht a.g + 2*log (2*n:ℝ) + 5*log 2 := by
  have raw := a.raw_rad hp s.toParts fail
  have slack : (((L.map (fun p => k/p)).sum:ℕ):ℝ)+11 ≤ k := by exact_mod_cast s.slack
  have len : (L.length:ℝ) ≤ 2 := by exact_mod_cast s.short
  have he : 0 ≤ ht a.g := by linarith [a.hsmall]
  linarith only [raw,mul_le_mul_of_nonneg_right slack he,
    mul_le_mul_of_nonneg_right len (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
#print axioms box_rad
end FieldData
end Granville
