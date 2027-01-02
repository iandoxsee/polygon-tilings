import Geo32

namespace Granville.Geometry32
open Geometry31

variable {n a b m C r s Y : ℕ} {A : Finset ℕ} {allowed : ℕ → ℕ → Prop}

/-- C is the positive distance of the starting phase below zero, in
units of 1/(2n). Crossing it changes the sign, with no other wrap. -/
lemma oneCrossing (cap : C < n) (phase : r*a+C ≡ 0 [MOD 2*n])
    (run : r*(b-a) < n)
    (lower : 0 < m) (lo : r*(m-1) < C) (hi : C ≤ r*m) :
    Cross n a b (a+m) r := by
  intro i ai ib
  let t := r*(i-a)
  have tn : t < n :=
    (Nat.mul_le_mul_left r (show i-a ≤ b-a by omega)).trans_lt run
  have eq : r*i+C ≡ t [MOD 2*n] := by
    have e := phase.add_right t
    rw [zero_add] at e
    have w : r*i+C = r*a+C+t := by
      change r*i+C = r*a+C+r*(i-a)
      rw [add_right_comm, ← Nat.left_distrib, Nat.add_sub_of_le ai]
    rw [w]
    exact e
  have qr : r*i % (2*n) < 2*n := Nat.mod_lt _ (by omega)
  change (r*i+C)%(2*n) = t%(2*n) at eq
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show C < 2*n by omega),
      Nat.mod_eq_of_lt (show t < 2*n by omega)] at eq
  have key : n < r*i%(2*n) ↔ t < C := by
    by_cases h : r*i%(2*n)+C < 2*n
    · rw [Nat.mod_eq_of_lt h] at eq
      omega
    · rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt (show r*i%(2*n)+C-2*n < 2*n by omega)] at eq
      omega
  rw [key]
  constructor
  · intro lt
    by_contra! ge
    have h : r*m ≤ t := Nat.mul_le_mul_left _ (by omega)
    omega
  · intro lt
    exact lt_of_le_of_lt (Nat.mul_le_mul_left r (show i-a ≤ m-1 by omega)) lo

/-- Y is the increment in the starting phase. -/
lemma companion (p : s*a+C ≡ Y [MOD 2*n]) (h : C ≤ Y)
    (cap : Y-C + s%(2*n)*(b-a) < n) : PositiveBlock n (b-a) a s := by
  have e : s*a ≡ Y-C [MOD 2*n] := by
    apply Nat.ModEq.add_right_cancel' C
    rw [Nat.sub_add_cancel h]
    exact p
  change s*a%(2*n) = (Y-C)%(2*n) at e
  rw [Nat.mod_eq_of_lt (show Y-C < 2*n by omega)] at e
  unfold PositiveBlock
  rwa [e]

def Bracket (allowed : ℕ → ℕ → Prop) (n a b m : ℕ) :=
  ∃ r s C Y, allowed r s ∧ C < n ∧ r*a+C ≡ 0 [MOD 2*n] ∧ r*(b-a)<n ∧
    r*(m-1)<C ∧ C ≤ r*m ∧ s*a+C ≡ Y [MOD 2*n] ∧ C ≤ Y ∧
    Y-C + s%(2*n)*(b-a) < n

theorem supply_of_brackets (pos : 0 < m) (hj : a+m ∈ A) (endpt : a+m < b)
    (lo : Bracket allowed n a b m) (hi : Bracket allowed n a b (m+1)) :
    Supply allowed A n a b := by
  have aux (k : ℕ) (kp : 0 < k) (t : Bracket allowed n a b k) :
      ∃ r s, allowed r s ∧ PositiveBlock n (b-a) a s ∧ Cross n a b (a+k) r := by
    obtain ⟨r,s,C,Y,ok,cap,ph,run,u,v,p,h,w⟩ := t
    exact ⟨r,s,ok,companion p h w,oneCrossing cap ph run kp u v⟩
  exact Or.inr ⟨a+m,hj,by omega,endpt,aux m pos lo,aux (m+1) (by omega) hi⟩

#print axioms oneCrossing
#print axioms companion
#print axioms supply_of_brackets
end Granville.Geometry32
