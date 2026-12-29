import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
/-! Local obstruction for m = 21 with a nontrivial remaining cofactor. -/
namespace FirstPrimes.Pair21
abbrev Test := ℕ × ℕ
def casesFor : ℕ → List (List Test)
  | 0 => [[(7, 3), (7, 5)], [(21, 2), (21, 4)], [(3, 2), (7, 2), (7, 4), (21, 8)]]
  | 1 => [[(3, 2)]]
  | 2 => [[(7, 4), (7, 5)], [(21, 4), (21, 10)], [(3, 2), (7, 3), (7, 4), (7, 6), (21, 5), (21, 8), (21, 11), (21, 16)], [(3, 2), (7, 2), (7, 4), (7, 6), (21, 2), (21, 4), (21, 5), (21, 8), (21, 17)]]
  | 3 => [[(7, 2)], [(7, 4)]]
  | 4 => [[(3, 2)]]
  | 5 => [[(7, 2), (7, 3), (7, 4)], [(7, 3), (7, 6)], [(3, 2), (7, 2), (7, 3), (21, 4), (21, 5), (21, 8), (21, 11)]]
  | 6 => [[(7, 3), (7, 5)], [(3, 2), (7, 2), (7, 4), (21, 8)]]
  | 7 => [[(3, 2)]]
  | 8 => [[(7, 2), (7, 3), (7, 4)], [(7, 3), (7, 6)], [(3, 2), (7, 5), (21, 5), (21, 11), (21, 13), (21, 16)], [(7, 3), (21, 5), (21, 8), (21, 11), (21, 17), (21, 20)]]
  | 9 => [[(7, 4), (7, 5)], [(7, 3), (7, 6), (21, 13)]]
  | 10 => [[(3, 2)]]
  | 11 => [[(7, 4), (7, 5)], [(7, 3), (7, 6), (21, 13)]]
  | 12 => [[(7, 2), (7, 3), (7, 4)], [(7, 3), (7, 6)], [(3, 2), (7, 5), (21, 5), (21, 11), (21, 13), (21, 16)], [(7, 3), (21, 5), (21, 8), (21, 11), (21, 17), (21, 20)]]
  | 13 => [[(3, 2)]]
  | 14 => [[(7, 3), (7, 5)], [(3, 2), (7, 2), (7, 4), (21, 8)]]
  | 15 => [[(7, 2), (7, 3), (7, 4)], [(7, 3), (7, 6)], [(3, 2), (7, 2), (7, 3), (21, 4), (21, 5), (21, 8), (21, 11)]]
  | 16 => [[(3, 2)]]
  | 17 => [[(7, 2)], [(7, 4)]]
  | 18 => [[(7, 4), (7, 5)], [(21, 4), (21, 10)], [(3, 2), (7, 3), (7, 4), (7, 6), (21, 5), (21, 8), (21, 11), (21, 16)], [(3, 2), (7, 2), (7, 4), (7, 6), (21, 2), (21, 4), (21, 5), (21, 8), (21, 17)]]
  | 19 => [[(3, 2)]]
  | 20 => [[(7, 3), (7, 5)], [(21, 2), (21, 4)], [(3, 2), (7, 2), (7, 4), (21, 8)]]
  | _ => []

def units : List ℕ := [1,2,4,5,8,10,11,13,16,17,19,20]
def allowed (t : Test) : Bool :=
  let (d,u) := t
  decide ((d=3 ∨ d=7 ∨ d=21) ∧ 1<u ∧ u<d ∧ Nat.gcd u d=1)
def entry (a j : ℕ) (t : Test) : ℕ :=
  let (d,u) := t
  ((u-1)*j+a)/d + u*j/d + j/d + a/d
def high (x v : ℕ) : ℕ := if 2*(x%v)>v then 1 else 0
def symbol (d x : ℕ) :=
  if d=21 then high x 21 + high x 3 + high x 7 else high x d
def target (l : ℕ) (t : Test) :=
  let (d,u) := t
  let b := (21/d)*l
  symbol d ((b*u)^11) + symbol d (b^11)

def good (a l : ℕ) (rs : List Test) : Bool :=
  rs.all allowed && units.all (fun j => (rs.map (entry a j)).sum % 2 == 0) &&
    (rs.map (target l)).sum % 2 == 1

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem certificate : ∀ a l : Fin 21, Nat.gcd l.val 21 = 1 →
    ((casesFor a.val).any (good a.val l.val)) = true := by
  decide +kernel

private theorem swap (rs : List Test) (js : List ℕ) (f : Test → ℕ → ZMod 2) :
    (rs.map fun t => (js.map (f t)).sum).sum =
      (js.map fun j => (rs.map fun t => f t j).sum).sum := by
  induction rs with
  | nil => simp
  | cons a rs ih => simp only [List.map_cons,List.sum_cons,ih,List.sum_map_add]

theorem excluded (a l : Fin 21) (hl : Nat.gcd l.val 21 = 1) (x : ℕ → ZMod 2) :
    ¬ ∀ t : Test, allowed t = true →
      (units.map fun j => (entry a.val j t : ZMod 2) * x j).sum =
        (target l.val t : ZMod 2) := by
  intro fit
  obtain ⟨rs,_,hr⟩ := List.any_eq_true.mp (certificate a l hl)
  simp only [good,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hr
  have one : (rs.map fun t => (target l.val t : ZMod 2)).sum = 1 := by
    have v := congrArg (fun n : ℕ => (n : ZMod 2)) hr.2
    simpa only [ZMod.natCast_mod,Nat.cast_list_sum,List.map_map,
      Function.comp_def,Nat.cast_one] using v
  have zero (j : ℕ) (hj : j ∈ units) :
      (rs.map fun t => (entry a.val j t : ZMod 2) * x j).sum = 0 := by
    have v := congrArg (fun n : ℕ => (n : ZMod 2)) (hr.1.2 j hj)
    simp only [ZMod.natCast_mod,Nat.cast_list_sum,List.map_map,
      Function.comp_def,Nat.cast_zero] at v
    rw [List.sum_map_mul_right,v,zero_mul]
  have eq := List.map_congr_left (l:=rs) (fun t ht => fit t (hr.1.1 t ht))
  have h := congrArg List.sum eq
  rw [one,swap rs units (fun t j => (entry a.val j t : ZMod 2) * x j),
      List.map_congr_left zero] at h
  simp at h

#print axioms excluded
end FirstPrimes.Pair21
