import TwoProbes
namespace Granville.MinusOne
open Granville.TwoProbes
set_option maxHeartbeats 16000000
set_option maxRecDepth 6000

def endpoints : List Nat := [0,105,140,210,252,280,315,360,420,504,525,560,630,
  700,720,735,756,840,945,980,1008,1050,1080,1120,1155,1260]
def arc (a b : Nat) : Bool :=
  let neg := fun (ks : List Nat) => (ks.map fun k => k*a/2520).sum%2 == 1
  let h := neg [2,6,3,9,4,12,6,18]
  let r := neg [6,2,9,3] ^^ h
  let t := neg [8,4,7,1] ^^ h
  let s := neg [5,1,10,2] ^^ h
  let u := neg [8,18,24]
  let v := neg [1,3,7,9]
  let w := neg [4,10,12]
  a < b && ([1,2,3,4,5,6,7,8,9,10,12,18,24].all fun k => k*a/2520 == (k*b-1)/2520) &&
    (if !r && !t then !v else if r && s then !u && !w else (u == v) && !w)
theorem signs : endpoints.head? = some 0 ∧ endpoints.getLast? = some 1260 ∧
    ((endpoints.zip endpoints.tail).all fun q => arc q.1 q.2) = true := by decide +kernel

def xi (i : Nat) : F := (1,eta i ^^^ 1)
def H := plus (plus (xi 2) (xi 3)) (plus (xi 4) (xi 6))
def r := plus (arm 2 4) (arm 3 6)
def t := plus (arm 2 6) (arm 3 4)
def s := plus (arm 2 3) (arm 4 6)
def U := plus (arm 13 11) (arm 13 5)
def V := plus (arm 2 1) (arm 8 1)
def W := plus (arm 3 1) (arm 11 1)
def fifth (x : F) := times (times x x) (cube x)

theorem aa : check (plus (times U (plus r t)) (times V (plus (plus r H) one)))
    (plus Y (fifth X)) (511,1844) = true := by decide +kernel
theorem ab : check (plus (times U (plus r H)) (times V (plus r s)))
    (0,1) (1364,5185) = true := by decide +kernel
theorem ba : check (times W (plus r t))
    (plus (plus X X') (cube X)) (31,60) = true := by decide +kernel
theorem bb : check (times W (plus r H))
    (plus X X') (84,187) = true := by decide +kernel

def coeff (j : Nat) : Bool := [1,3,4,5,12,13,14,16,18,20,21,23].contains (j%24)
def prod (i : Nat) : Bool :=
  (([0,1,2,4,5,6,8,9,10].filter fun k => coeff ((i+36+k)%41)).length%2)
    == (if i==0 then 0 else 1)
theorem cyclic : (List.range 41).all prod = true := by decide +kernel

/-- C_i denotes the partial character sum at i/24.
    Add the three retained intervals, then count the nonsquares. -/
theorem nonsquares (n c1 c2 c3 c5 c6 c7 c8 c9 c10 c11 k : Int)
    (a : c8 = c2) (b : c10 = -c2)
    (d2 : c2 = c1 - c11) (d10 : c10 = c5 - c7)
    (d6 : c6 = c3 - c9) (t3 : -c3 = c1 + c9 - c7)
    (par : c9 % 2 = (9*n+6)%2)
    (count : 6*n+4-2*k = (c5-c2)+(c8-c6)-c11) : k%2=0 := by omega

theorem triangular (z x y : Bool) (first : x = false)
    (second : ((z && x) ^^ y) = false) : x = false ∧ y = false := by
  subst x
  simpa using second

/-- At the opposite twist one explicit row remains, on labels 2,3,4,5. -/
def fine : List Nat := [0,84,105,140,168,210,252,280,315,336,360,420,504,525,560,588,
  630,672,700,720,735,756,840,924,945,980,1008,1050,1080,1092,1120,1155,1176,1260]
def other (a b : Nat) : Bool :=
  let neg := fun (ks : List Nat) => (ks.map fun k => k*a/2520).sum%2 == 1
  let h := neg [2,6,4,12,3,9,6,18,4,12,8,24,5,15,10,30]
  let r1 := neg [6,2,8,2] ^^ h
  let t1 := neg [7,3,7,1] ^^ h
  let s1 := neg [5,1,9,1] ^^ h
  let u := neg [1,3,4,8,18,24]
  let v := neg [1,3,4]
  a < b && ([1,2,3,4,5,6,7,8,9,10,12,15,18,24,30].all fun k => k*a/2520 == (k*b-1)/2520) &&
    (if !r1 && !t1 then !v else if r1 && s1 then !u else (u == v))
theorem otherSigns : fine.head? = some 0 ∧ fine.getLast? = some 1260 ∧
    ((fine.zip fine.tail).all fun q => other q.1 q.2) = true := by decide +kernel

def h0 := plus (plus (xi 2) (xi 3)) (plus (xi 4) (xi 5))
def h1 := plus h0 (times h0 h0)
def r1 := plus (arm 2 4) (arm 3 5)
def t1 := plus (arm 2 5) (arm 3 4)
def s1 := plus (arm 2 3) (arm 4 5)
def v1 := plus (arm 2 1) (arm 3 1)
def u1 := plus v1 U
def yPair := plus (cube Y) (cube Y')
theorem otherFirst : check (plus (times u1 (plus r1 t1)) (times v1 (plus (plus r1 h1) one)))
    yPair (11193,19924) = true := by decide +kernel
theorem otherSecond : check (plus (times u1 (plus r1 h1)) (times v1 (plus r1 s1)))
    (plus yPair (cube X')) (40453,1633524) = true := by decide +kernel

def b (p i j : Nat) : Nat :=
  ((List.range (p/2+1)).filter fun k => i*k%p%3 == 1 && j*k%p%3 == 1).length
def terminal (p : Nat) := (b p 2 4 + b p 2 6 + b p 3 4 + b p 3 6)%2
theorem period : terminal 17 = 0 ∧ terminal 41 = 0 ∧ terminal 65 = 1 := by decide +kernel

theorem plusPeriod : (b 137 4 2 + b 137 4 5 + b 137 3 2 + b 137 3 5)%2 = 1 := by decide +kernel

#print axioms plusPeriod
#print axioms period
#print axioms otherSigns
#print axioms otherFirst
#print axioms otherSecond
#print axioms signs
#print axioms aa
#print axioms ab
#print axioms ba
#print axioms bb
#print axioms cyclic
#print axioms nonsquares
#print axioms triangular
end Granville.MinusOne
