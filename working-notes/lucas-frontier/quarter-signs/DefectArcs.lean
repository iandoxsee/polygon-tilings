import Init
namespace Granville.DefectArcs
set_option maxHeartbeats 4000000

def fold (x : Nat) := min (x%512) (512-x%512)

/-- On a grid arc each folded angle stays in the same linear branch
    and does not cross either pole of the two odd centers. -/
def safe (k i : Nat) : Bool :=
  2*k*i/512 == 2*k*(i+1)/512 &&
  6*fold (k*i)/512 == 6*fold (k*(i+1))/512 &&
  0 < fold (k*i) && fold (k*i) < 256 &&
  0 < fold (k*(i+1)) && fold (k*(i+1)) < 256

def apart (u v i : Nat) : Bool :=
  (fold (u*i) < fold (v*i) && fold (u*(i+1)) < fold (v*(i+1))) ||
  (fold (v*i) < fold (u*i) && fold (v*(i+1)) < fold (u*(i+1)))

def stable (a b i : Nat) : Bool :=
  [a,2*a,b,2*b].all (fun k => safe k i) &&
  apart a (2*a) i && apart b (2*b) i && apart a b i &&
  apart a (2*b) i && apart (2*a) b i && apart (2*a) (2*b) i

def least (u v i r : Nat) : Nat :=
  let a := fold (u*i)
  let b := fold (2*u*i)
  let c := fold (v*i)
  let e := fold (2*v*i)
  let k := ([a,b,c,e].filter (fun t => 6*t > 512*r)).length % 2 == 1
  let R := xor (xor (decide (a<c)) (decide (b<e))) k
  let T := xor (xor (decide (a<e)) (decide (b<c))) k
  let S := xor (xor (decide (a<b)) (decide (c<e))) k
  if !R && !T then 0 else if R && S then 1 else 2

def arcs : Nat → Nat → Nat × Nat
  | 3,1 => (1, 65)
  | 3,2 => (1, 57)
  | 4,1 => (1, 52)
  | 4,3 => (1, 43)
  | 5,1 => (1, 43)
  | 5,2 => (1, 37)
  | 5,3 => (1, 35)
  | 5,4 => (1, 35)
  | 6,1 => (1, 37)
  | 6,5 => (1, 29)
  | 7,1 => (1, 33)
  | 7,2 => (1, 29)
  | 7,3 => (1, 26)
  | 7,4 => (1, 25)
  | 7,5 => (1, 27)
  | 7,6 => (1, 27)
  | 8,1 => (1, 29)
  | 8,3 => (1, 24)
  | 8,5 => (1, 22)
  | 8,7 => (1, 43)
  | 9,1 => (24, 27)
  | 9,2 => (1, 24)
  | 9,4 => (1, 20)
  | 9,5 => (1, 19)
  | 9,7 => (1, 19)
  | 9,8 => (1, 38)
  | 10,1 => (1, 27)
  | 10,3 => (1, 20)
  | 10,7 => (1, 19)
  | 10,9 => (1, 48)
  | 11,1 => (1, 40)
  | 11,2 => (1, 20)
  | 11,3 => (8, 21)
  | 11,4 => (1, 18)
  | 11,5 => (4, 20)
  | 11,6 => (1, 16)
  | 11,7 => (1, 16)
  | 11,8 => (1, 20)
  | 11,9 => (1, 32)
  | 11,10 => (1, 43)
  | 12,1 => (1, 37)
  | 12,5 => (1, 16)
  | 12,7 => (1, 15)
  | 12,11 => (1, 40)
  | _,_ => (0,0)

def pass (a b : Nat) : Bool :=
  let (i,j) := arcs a b
  i < j && j < 256 && stable a b i && stable a b j &&
  [0,1,2].all (fun r => least a b i r != least a b j r)

theorem allSmall : ((List.range 13).all fun a =>
    (List.range a).all fun b =>
      a < 3 || b == 0 || Nat.gcd a b != 1 || pass a b) = true := by
  decide +kernel

#print axioms allSmall
end Granville.DefectArcs
