import Init
namespace Granville.TwoProbes
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

def cuts : List Nat := [0, 20020, 27720, 30030, 36036, 40040, 45045, 55440, 60060, 72072, 80080, 83160, 90090, 100100, 108108, 110880, 120120, 135135, 138600, 140140, 144144, 150150, 160160, 166320, 180180]
def slopes : List Nat := [1,2,3,4,5,6,8,9,10,12,13,18]
def onArc (a b : Nat) : Bool :=
  let parity := fun (ks : List Nat) =>
    ((ks.map fun k => k*a/360360).sum % 2 == 1)
  let r := parity [8,6,13,9]
  let t := parity [12,10,9,5]
  let s := parity [3,1,18,4]
  let u := !(parity [18])
  let v := parity [4,5,9]
  let w := parity [1,4,9,12]
  a < b && (slopes.all fun k => k*a/360360 == (k*b-1)/360360) &&
    (if !r && !t then !v && !w else if r && s then !u else (u == v) && !w)
theorem realSigns : cuts.head? = some 0 ∧ cuts.getLast? = some 180180 ∧
    ((cuts.zip cuts.tail).all fun q => onArc q.1 q.2) = true := by decide +kernel

/-- Polynomial bits, lowest degree first. -/
def mulAux (x y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if y == 0 then 0 else
      (if y%2 == 1 then x else 0) ^^^ (mulAux (2*x) (y/2) n)
def pm (x y : Nat) := mulAux x y y.log2.succ
abbrev F := Nat × Nat
def plus (x y : F) : F := (pm x.1 y.2 ^^^ pm y.1 x.2, pm x.2 y.2)
def times (x y : F) : F := (pm x.1 y.1, pm x.2 y.2)
def cube (x : F) := times x (times x x)
def eta : Nat → Nat
  | 0 => 0
  | 1 => 2
  | n+2 => 2*eta (n+1) ^^^ eta n
def arm (i j : Nat) : F := (eta j,eta i ^^^ eta j)
def one : F := (1,1)
def R := plus (arm 1 7) (arm 2 11)
def T := plus (arm 1 11) (arm 2 7)
def S := plus (arm 1 2) (arm 7 11)
def u := plus one (arm 10 8)
def v := plus (arm 3 1) (arm 7 2)
def w := plus (arm 5 4) (arm 8 4)
def X : F := (1,3)
def X' : F := (1,11)
def Y : F := (1,2)
def Y' : F := (1,10)
def check (a b c : F) : Bool :=
  let z := plus b (plus c (times c c))
  (a.2 != 0) && (z.2 != 0) && (pm a.1 z.2 == pm a.2 z.1)

theorem firstFirst : check (plus (times u (plus R T)) (times v (plus R one)))
    (plus X X') (35,120) = true := by decide +kernel
theorem firstSecond : check (plus (times u R) (times v (plus R S)))
    (plus (plus X X') (cube X)) (133,312) = true := by decide +kernel
theorem secondFirst : check (times w (plus R one))
    (plus (plus (cube Y) (cube Y')) (cube X)) (61,116) = true := by decide +kernel
theorem secondSecond : check (times w (plus R S)) (cube X') (41,156) = true := by
  decide +kernel

/-- Folding under multiplication by two and three gives zero interval sum. -/
theorem interval (a b c d : Int) (triple : a+d=0) (twice : b=a-d)
    (third : b=2*c) : c-a=0 := by omega

/-- The same two observations work at every depth for both parities. -/
theorem synchronize (n x y : Bool)
    (p : (x ^^ (n && y)) = false)
    (q : (x ^^ ((!n) && y)) = false) : x = false ∧ y = false := by
  revert p q
  cases n <;> cases x <;> cases y <;> decide

/-- Cyclic convolution with (1+z+z⁻¹)^3. Test interior residues,
    then the first and last three positions with wrapping, p ≡ 5 mod 12. -/
def keep (i : Nat) : Bool := !([0,5,8,9].contains (i%12))
def maskCheck (p i : Nat) : Bool :=
  let v := [i+p-3,i+p-2,i+p,i+p+2,i+p+3]
  (((v.filter fun j => keep (j%p)).length % 2) == (if i==0 then 0 else 1))
theorem mask : ((List.range 29).all (maskCheck 29)) = true := by decide +kernel

def pairTrace (m i j : Nat) : Bool :=
  let p := m % (8*i*j)
  let common := (List.range (p/2+1)).filter fun k =>
    (2 ≤ i*k%p%4) && (2 ≤ j*k%p%4)
  common.length%2 == 1
def succeeds (p : Nat) : Bool :=
  let b := pairTrace p
  (b 1 7 ^^ b 1 11 ^^ b 2 7 ^^ b 2 11) ||
    (b 1 7 ^^ b 7 11 ^^ b 1 2 ^^ b 2 11)
def residues := ((List.range 154).map fun i => 8*i+1).filter fun p =>
  (p%7 != 0) && (p%11 != 0)
set_option maxHeartbeats 24000000 in
theorem evenCount : residues.length = 120 ∧ (residues.filter succeeds).length = 84 := by
  decide +kernel

#print axioms mask
#print axioms evenCount
#print axioms realSigns
#print axioms firstFirst
#print axioms firstSecond
#print axioms secondFirst
#print axioms secondSecond
#print axioms interval
#print axioms synchronize
end Granville.TwoProbes
