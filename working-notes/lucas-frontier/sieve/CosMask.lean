import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A binary Gauss lemma for odd cosine factors. Ian Doxsee used
Astra 6.3 extensively. -/
namespace FirstPrimes.CosMask
open Finset

def mask (L x : ℕ) : ℤ :=
  if 2*L < x%(8*L) ∧ x%(8*L)<6*L then 1 else 0
def centered (L x : ℕ) : ℤ :=
  let r : ℤ := (x%(8*L):ℕ)
  if r<2*L then r else if r<6*L then r-4*L else r-8*L
def index (L c i : ℕ) := (centered L (c*(2*i+1))).natAbs/2

lemma centered_data {L x : ℕ} (pos : 0<L) (odd : x%2=1) :
    (centered L x).natAbs < 2*L ∧ (centered L x).natAbs%2=1 ∧
    ∃ t : ℤ, (x : ℤ)=centered L x + 4*L*(mask L x + 2*t) := by
  have h := Nat.mod_lt x (show 0<8*L by omega)
  have z : x%(8*L)%2=1 := by
    rw [Nat.mod_mod_of_dvd x (show 2∣8*L by exact ⟨4*L,by ring⟩),odd]
  let q : ℤ := (x/(8*L) : ℕ)
  have eq : (x:ℤ)=(x%(8*L):ℕ)+8*(L:ℤ)*q := by
    dsimp [q]
    exact_mod_cast (Nat.mod_add_div x (8*L)).symm
  unfold centered mask
  dsimp only
  split
  · rw [if_neg (by omega)]
    exact ⟨by omega,by omega,q,by linear_combination eq⟩
  split
  · rw [if_pos (by omega)]
    exact ⟨by omega,by omega,q,by linear_combination eq⟩
  rw [if_neg (by omega)]
  exact ⟨by omega,by omega,q+1,by linear_combination eq⟩

lemma odd_mul {c : ℕ} (hc : c%2=1) (i : ℕ) : c*(2*i+1)%2=1 := by
  rw [Nat.mul_mod,hc,one_mul,Nat.mod_mod]; omega

lemma in_range {L c : ℕ} (pos : 0<L) (hc : c%2=1) (i : ℕ) :
    index L c i ∈ range L ∧ 2*index L c i+1=(centered L (c*(2*i+1))).natAbs := by
  have h := centered_data pos (odd_mul hc i)
  rw [mem_range]
  unfold index
  omega

lemma congruent {L x : ℕ} (pos : 0<L) (odd : x%2=1) :
    (x:ℤ) ≡ centered L x [ZMOD (↑(4*L:ℕ):ℤ)] := by
  obtain ⟨t,ht⟩ := (centered_data pos odd).2.2
  rw [Int.modEq_iff_dvd]
  refine ⟨-(mask L x+2*t),?_⟩
  push_cast
  linear_combination -ht

lemma permutes {L c i j : ℕ} (pos : 0<L) (hc : c%2=1) (cop : Nat.Coprime (4*L) c)
    (hi : i∈range L) (hj : j∈range L) (e : index L c i=index L c j) : i=j := by
  rw [mem_range] at hi hj
  have eq := (in_range pos hc i).2.symm.trans ((congrArg (fun n => 2*n+1) e).trans (in_range pos hc j).2)
  have a := congruent pos (odd_mul hc i)
  have b := congruent pos (odd_mul hc j)
  rcases Int.natAbs_eq_natAbs_iff.mp eq with h|h
  · rw [h] at a
    have r := Nat.ModEq.cancel_left_of_coprime cop (Int.natCast_modEq_iff.mp (a.trans b.symm))
    have t := r.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have t := a.add b
  rw [h,neg_add_cancel,←Nat.cast_add,←Nat.cast_zero] at t
  have v := Int.natCast_modEq_iff.mp t
  rw [←mul_add] at v
  have v' : c*((2*i+1)+(2*j+1)) ≡ c*0 [MOD 4*L] := by simpa using v
  have z := Nat.ModEq.cancel_left_of_coprime cop v'
  have t' := z.eq_of_lt_of_lt (by omega) (by omega)
  omega

def square (i : ℕ) : ℤ := (2*(i:ℤ)+1)^2
lemma perm_sum {L c : ℕ} (pos : 0<L) (hc : c%2=1) (cop : Nat.Coprime (4*L) c) :
    ∑ i ∈ range L, square (index L c i)=∑ i ∈ range L, square i := by
  apply sum_bij (fun i _ => index L c i)
  · exact fun i _ => (in_range pos hc i).1
  · exact fun _ h _ g => permutes pos hc cop h g
  · intro b hb
    obtain ⟨a,ha,e⟩ := surj_on_of_inj_on_of_card_le
      (s:=range L) (t:=range L) (fun i _ => index L c i)
      (fun i _ => (in_range pos hc i).1) (fun _ _ h g => permutes pos hc cop h g) le_rfl b hb
    exact ⟨a,ha,e.symm⟩
  · intro i _; rfl

lemma square_sum (L : ℕ) : 3*(∑ i∈range L, square i)=(L:ℤ)*(4*L^2-1) := by
  induction L with
  | zero => simp
  | succ j h =>
    rw [sum_range_succ,mul_add,h]
    unfold square
    push_cast
    ring

lemma square_step {L x : ℕ} (pos : 0<L) (odd : x%2=1) :
    16*(L:ℤ) ∣ (x:ℤ)^2 - centered L x ^ 2 - 8*L*mask L x := by
  obtain ⟨_,h,t,e⟩ := centered_data pos odd
  obtain ⟨r,hr⟩ : ∃ r : ℤ, centered L x = 2*r+1 := ⟨centered L x / 2,by omega⟩
  refine ⟨r*mask L x + t*centered L x + L*(mask L x+2*t)^2,?_⟩
  rw [e,hr]
  ring

lemma square_congruence {L c : ℕ} (pos : 0<L) (hc : c%2=1) (i : ℕ) :
    16*(L:ℤ) ∣ (c:ℤ)^2*square i - square (index L c i) - 8*L*mask L (c*(2*i+1)) := by
  have h := square_step pos (odd_mul hc i)
  have t : square (index L c i)=centered L (c*(2*i+1)) ^ 2 := by
    have z := (in_range pos hc i).2
    unfold square
    have u : (2*(index L c i:ℤ)+1)=(centered L (c*(2*i+1))).natAbs := by exact_mod_cast z
    rw [u,Int.natCast_natAbs]
    rcases le_total 0 (centered L (c*(2*i+1))) with ha|ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha,neg_sq]
  rw [t]
  unfold square
  rw [←mul_pow]
  push_cast at h
  exact h

def count (L c : ℕ) : ℤ := ∑ i∈range L, mask L (c*(2*i+1))
lemma total_congruence {L c : ℕ} (pos : 0<L) (hc : c%2=1) (cop : Nat.Coprime (4*L) c) :
    16 ∣ ((c:ℤ)^2-1)*(4*(L:ℤ)^2-1)-24*count L c := by
  have a := Finset.dvd_sum (s:=range L) (fun i _ => square_congruence pos hc i)
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,perm_sum pos hc cop,←mul_sum] at a
  obtain ⟨w,hw⟩ := a
  refine ⟨3*w,?_⟩
  apply mul_left_cancel₀ (show (L:ℤ)≠0 by omega)
  unfold count
  linear_combination 3*hw-((c:ℤ)^2-1)*square_sum L

lemma odd_square {c : ℕ} (hc : c%2=1) :
    ((c:ℤ)^2-1)%16 = if c%8=3 ∨ c%8=5 then 8 else 0 := by
  have y : (c:ℤ)=8*(↑(c/8:ℕ):ℤ)+↑(c%8:ℕ) := by omega
  have t : ((c:ℤ)^2-1)%16=((↑(c%8:ℕ):ℤ)^2-1)%16 := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(↑(c/8:ℕ):ℤ)*(4*↑(c/8:ℕ)+↑(c%8:ℕ)),?_⟩
    rw [y]
    ring
  rw [t]
  have z : c%8=1 ∨ c%8=3 ∨ c%8=5 ∨ c%8=7 := by omega
  rcases z with e|e|e|e <;> rw [e] <;> decide

theorem gauss {L c : ℕ} (pos : 0<L) (hc : c%2=1) (cop : Nat.Coprime (4*L) c) :
    count L c %2 = if c%8=3 ∨ c%8=5 then 1 else 0 := by
  obtain ⟨w,hw⟩ := total_congruence pos hc cop
  have o := odd_square hc
  obtain ⟨k,hk⟩ : ∃ k : ℤ, ((c:ℤ)^2-1)=8*k := ⟨((c:ℤ)^2-1)/8,by split at o <;> omega⟩
  rw [hk] at hw
  have e : -8*k-24*count L c=16*(w-2*k*L^2) := by linear_combination hw
  split_ifs at * <;> omega

theorem power_mask {v c : ℕ} (hc : c%2=1) :
    count (2^v) c %2 = if c%8=3 ∨ c%8=5 then 1 else 0 := by
  apply gauss (by exact Nat.two_pow_pos v) hc
  have h := Nat.Coprime.pow_left (2+v) (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hc))
  rw [pow_add] at h
  exact h
end FirstPrimes.CosMask
