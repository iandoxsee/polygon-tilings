import CosMask
import Mathlib.Algebra.BigOperators.Intervals
namespace FirstPrimes.CosMask
open Finset

lemma reflect {L x y c : ℕ} (pos : 0<L) (odd : x%2=1) (hc : c%2=1)
    (eq : x+y=c*(4*L)) : mask L x+mask L y=1 := by
  have a := Nat.mod_lt x (show 0<8*L by omega)
  have b := Nat.mod_lt y (show 0<8*L by omega)
  have o : x%(8*L)%2=1 := by
    rw [Nat.mod_mod_of_dvd x (show 2∣8*L by exact ⟨4*L,by ring⟩),odd]
  have h : (x%(8*L)+y%(8*L))%(8*L)=4*L := by
    obtain ⟨j,hj⟩ := Nat.odd_iff.mpr hc
    rw [← Nat.add_mod,eq,hj,show (2*j+1)*(4*L)=4*L+j*(8*L) by ring,
        Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have h' : x%(8*L)+y%(8*L)=4*L ∨ x%(8*L)+y%(8*L)=12*L := by
    by_cases a' : x%(8*L)+y%(8*L)<8*L
    · exact Or.inl ((Nat.mod_eq_of_lt a').symm.trans h)
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega
  unfold mask
  split_ifs <;> omega

lemma even_block {L c : ℕ} (pos : 0<L) (hc : c%2=1) (k : ℕ) :
    ∑ i∈range (2*L), mask L (c*(2*(2*k*L+i)+1))=(L:ℤ) := by
  let F := fun i : ℕ => mask L (c*(2*(2*k*L+i)+1))
  have z : (∑ i∈range (2*L), (F i+F (2*L-1-i))) = 2*(L:ℤ) := by
    calc
      _ = ∑ _i∈range (2*L), (1:ℤ) := by
        refine sum_congr rfl ?_
        intro i hi
        rw [mem_range] at hi
        apply reflect (c:=c*(2*k+1)) pos (odd_mul hc _)
        · exact odd_mul hc k
        · rw [←mul_add, show 2*(2*k*L+i)+1+(2*(2*k*L+(2*L-1-i))+1) = (2*k+1)*(4*L) by nlinarith [show 2*L-1-i+i+1=2*L by omega]]; ring
      _ = _ := by simp
  rw [sum_add_distrib,sum_range_reflect] at z
  change (∑ i∈range (2*L), F i)=(L:ℤ)
  omega


lemma half_shift {L x : ℕ} (pos : 0<L) (odd : x%2=1) (j : ℕ) :
    mask L (x+j*(4*L)) ≡ mask L x+(j:ℤ) [ZMOD 2] := by
  have e : (x+j*(4*L))%2=1 := by rw [show j*(4*L)=4*(j*L) by ring]; omega
  obtain ⟨a,_,t,h⟩ := centered_data pos odd
  obtain ⟨b,_,u,g⟩ := centered_data pos e
  push_cast at g
  let z := mask L (x+j*(4*L))+2*u-mask L x-2*t-j
  have d : centered L x - centered L (x+j*(4*L))=4*(L:ℤ)*z := by
    dsimp [z]
    linear_combination g-h
  have hz : z = 0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with r|r
    · have t0 := mul_le_mul_of_nonneg_left (show z≤-1 by omega) (show 0≤4*(L:ℤ) by omega)
      omega
    · have t0 := mul_le_mul_of_nonneg_left (show 1≤z by omega) (show 0≤4*(L:ℤ) by omega)
      omega
  dsimp [z] at hz
  exact show _ % 2 = _ % 2 from by omega

lemma odd_blocks {L c : ℕ} (pos : 0<L) (hc : c%2=1) (k : ℕ) :
    (∑ i∈range ((2*k+1)*L), mask L (c*(2*i+1))) ≡
      (k:ℤ)*L + count L c + L*(c*k:ℤ) [ZMOD 2] := by
  have A (r : ℕ) : (∑ i∈range (2*r*L), mask L (c*(2*i+1))) = (r:ℤ)*L := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2*(r+1)*L=2*r*L+2*L by ring,sum_range_add,ih,even_block pos hc]
      push_cast
      ring
  rw [add_mul,one_mul,sum_range_add,A,add_assoc]
  apply Int.ModEq.add_left
  unfold count
  rw [show (L:ℤ)*(c*k:ℤ)=(∑ _i∈range L,(c*k:ℤ)) by simp,←sum_add_distrib]
  apply Int.modEq_iff_dvd.mpr
  rw [←sum_sub_distrib]
  apply dvd_sum
  intro i _
  apply Int.modEq_iff_dvd.mp
  rw [show c*(2*(2*k*L+i)+1)=c*(2*i+1)+(c*k)*(4*L) by ring,←Nat.cast_mul]
  exact half_shift pos (odd_mul hc i) _

theorem upper_pair {v c : ℕ} (hc : c%2=1) (k : ℕ) :
    (∑ i∈range ((2*k+1)*2^v), (mask (2^v) (c*(2*i+1))+mask (2^v) (3*c*(2*i+1))))%2=1 := by
  have h3 : (3*c)%2=1 := by omega
  have a := odd_blocks (Nat.two_pow_pos v) hc k
  have b := odd_blocks (Nat.two_pow_pos v) h3 k
  have h := a.add b
  unfold Int.ModEq at h
  rw [sum_add_distrib,h]
  have x := power_mask (v:=v) hc
  have y := power_mask (v:=v) h3
  rw [Nat.cast_mul,Nat.cast_ofNat,show (↑(2^v:ℕ):ℤ)*(3*(c:ℤ)*k)=3*(↑(2^v:ℕ)*(c*k:ℤ)) by ring]
  split_ifs at x y <;> omega

end FirstPrimes.CosMask
