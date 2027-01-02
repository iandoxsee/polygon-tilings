import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Granville.Geometry29
open Finset

/-- A family of permitted multipliers hits every integer window of length J. -/
def Dense (J : ℕ) (good : ℕ → Prop) : Prop :=
  ∀ k : ℕ, ∃ t : ℕ, k < t ∧ t ≤ k+J ∧ good t

/-- Parity condition for a one-sided set of offsets from a rational anchor.
C is the scaled distance to the next sine zero, L the distance between zeros. -/
def Parity (S : Finset ℕ) (C L : ℕ) (good : ℕ → Prop) : Prop :=
  ∀ r, good r → (∀ i ∈ S, r*i < C+L) →
    (S.filter fun i => C < r*i).card % 2 = 0

variable {m C L J : ℕ} {good : ℕ → Prop} {S : Finset ℕ}

theorem isolate (hm : m ∈ S) (top : ∀ i ∈ S, i ≤ m)
    (cl : C ≤ L) (test : Parity S C L good) {r : ℕ} (hr : good r)
    (cross : C < r*m) (near : r*m < 2*C) (small : r*(m-1) < C) : False := by
  have eq : (S.filter fun i => C < r*i) = {m} := by
    ext i
    rw [mem_filter,mem_singleton]
    refine ⟨fun ⟨hi,lt⟩ => ?_,fun e => e.symm ▸ ⟨hm,cross⟩⟩
    by_contra ne
    have le : i ≤ m-1 := by have := top i hi; omega
    exact (lt_asymm lt ((Nat.mul_le_mul_left r le).trans_lt small))
  have p := test r hr (fun i hi => (Nat.mul_le_mul_left r (top i hi)).trans_lt (by omega))
  rw [eq,card_singleton] at p
  omega

theorem linear (hm : m ∈ S) (top : ∀ i ∈ S, i ≤ m) (mp : 0<m)
    (cl : C ≤ L) (test : Parity S C L good) (freq : Dense J good) :
    C ≤ J*m^2 := by
  by_contra! h
  let k := C/m
  have c : k*m ≤ C := Nat.div_mul_le_self _ _
  have t : J*m ≤ k := (Nat.le_div_iff_mul_le mp).mpr (by nlinarith)
  obtain ⟨r,rk,rj,g⟩ := freq k
  have r1 : C < r*m := (Nat.div_lt_iff_lt_mul mp).mp rk
  have r2 : r*m ≤ C+k := by nlinarith [Nat.mul_le_mul_right m rj]
  have m1 : r*m = r*(m-1)+r := by rw [← Nat.mul_succ,show (m-1).succ=m by omega]
  have near : r*m < 2*C := by
    nlinarith [Nat.mul_le_mul_right m rj, Nat.le_mul_of_pos_right (J*m) mp]
  exact isolate hm top cl test g r1 near (by omega)

theorem squares (hm : m ∈ S) (top : ∀ i ∈ S, i ≤ m) (mp : 0<m)
    (cl : C ≤ L) (test : Parity S C L good) (freq : Dense J (fun t => good (t^2))) :
    C ≤ 16*J^2*m^3 := by
  by_contra! h
  let k := Nat.sqrt (C/m)
  have c : k^2*m ≤ C := (Nat.le_div_iff_mul_le mp).mp (Nat.sqrt_le' (C/m))
  have t : 4*J*m ≤ k := by
    have h1 := (Nat.le_div_iff_mul_le mp).mpr (show (4*J*m)^2*m ≤ C by nlinarith)
    have h2 : C/m < (k+1)^2 := Nat.lt_succ_sqrt' _
    nlinarith
  obtain ⟨u,uk,uj,g⟩ := freq k
  have r1 : C < u^2*m := (Nat.div_lt_iff_lt_mul mp).mp (by
    have h2 : C/m < (k+1)^2 := Nat.lt_succ_sqrt' _
    nlinarith)
  have r2 : u^2*m < C+u^2 := by
    have h3 : u^2 ≤ k^2 + 2*u*J := by nlinarith
    nlinarith [Nat.mul_le_mul_right m h3,Nat.mul_le_mul_left u t]
  have near : u^2*m < 2*C := by
    have h3 : u^2 ≤ k^2 + 2*u*J := by nlinarith
    have up : u ≤ 2*k := by nlinarith [Nat.le_mul_of_pos_right (4*J) mp]
    have kp : 0<k := by omega
    have j : 4*J ≤ k := (Nat.le_mul_of_pos_right (4*J) mp).trans t
    have ut : u^2 < 2*k^2 := by nlinarith
    nlinarith [Nat.mul_lt_mul_of_pos_right ut mp]
  have m1 : u^2*m = u^2*(m-1)+u^2 := by rw [← Nat.mul_succ,show (m-1).succ=m by omega]
  exact isolate hm top cl test g r1 near (by omega)

#print axioms linear
#print axioms squares
end Granville.Geometry29
