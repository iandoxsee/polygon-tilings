import Init
namespace Granville.ZeroWindow
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def rot (d x j : Nat) := (x <<< j &&& ((1 <<< d)-1)) ^^^ (x >>> (d-j))

def cyc (d x y : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => cyc d x y i ^^^ (if (x >>> i) % 2 == 1 then rot d y i else 0)

def orbit (p : Nat) (v : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => v (min x (p-x)) + 2 * orbit p v (3*x%p) i

def signVec (p : Nat) := orbit p (fun k => 3*k/p) 1 (p/2)
def digitVec (p : Nat) := orbit p (fun k => if k%3 == 1 then 1 else 0) 1 (p/2)

def rev (d x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => rev d x i + (((x >>> i) % 2) <<< ((d-i)%d))

def dual (p u : Nat) :=
  let d := p/2
  cyc d (rev d u d) (digitVec p) d

def invA : Nat := 0x7823ae7ebfdc1debe044a1ef82a5d3fad8c4e105586790609d4037b175b5dde4f3a84e8beec2c5a7614294247cfe90851f5090a240d3ce3655cd1424d5eacfa7bd82e1ddb7a01b897ad9ecdb2b45c8558a87de6f6f65a7aa195e96fece1bfc4a89ecac13
def invB : Nat := 0x7f972b6d75454c736f5630c7fd15d9a4592dad95e1bce5afc2135cc4b50aadd21d7363151280b116f9ef13516ed39e0658bdc2d8a30c936b14d647f04fdcadca4f3f92de7cc4a5a139d6fe17176f2233b592ba36bc51def1a72bd30771f21d07a39e5e5333df6790ec8149ef22d525bff9b44ddcca8a

def basic (p : Nat) : Bool :=
  (List.range (p-2)).all (fun j => p % (j+2) != 0) &&
  p % 24 == 17 && p/2 == 4*(p/8) && (p/8)%2 == 0 &&
  (2^(p/8))%p == p-1 &&
  (List.range (p/8-1)).all (fun i =>
    let t := 2^(i+1)%p
    t != 1 && t != p-1)

theorem sizes : basic 1601 = true ∧ basic 1889 = true := by decide +kernel

theorem inverses :
    cyc 800 invA (signVec 1601) 800 = 1 ∧
    cyc 944 invB (signVec 1889) 944 = 1 := by decide +kernel

def s (p a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => s p a i + (1 <<< ((2*i+1)*a%p))

def basis (p j : Nat) := s p j (p/2)
def eta (p k : Nat) := (1 <<< (k%p)) + (1 <<< (p-k%p))

def mask (p x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => eta p x ^^^ mask p (2*x%p) i

def prod (p x y : Nat) :=
  let z := cyc p x y p
  if z%2 == 0 then z else z ^^^ ((1 <<< p)-1)

def orbitBits (p x : Nat) :=
  orbit p (fun k => (x >>> k)%2) 1 (p/2)

def par (x : Nat) : Nat → Nat
  | 0 => x%2
  | i+1 => par (x ^^^ (x >>> (1 <<< i))) i

def coords (p x : Nat) (w : Nat) : Nat :=
  orbitBits p (prod p (mask p w (p/8)) x)

def cols (p x : Nat) := [coords p x 1,coords p x 3,coords p x 9]

def row (d h l : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => par (h &&& rot d x l) 10 + 2*row d h l xs

def logsA : List Nat := [0,52,1,244,53,2]
def logsB : List Nat := [0,52,1,104,244,53]
def logsC : List Nat := [0,740,1,536,188,741]

def rows (p u c : Nat) (js : List Nat) : List Nat :=
  let b := basis p
  let r := b 3 ^^^ b 5 ^^^ b 6 ^^^ b 10
  let t := b 7 ^^^ b 9 ^^^ b 2 ^^^ b 6
  let odd := fun k => b k ^^^ b (3*k)
  let z := if c == 0 then 0 else if c == 1 then
      odd 1 ^^^ odd 2 ^^^ odd 4 ^^^ odd 8 else odd 1 ^^^ odd 16
  let vs := cols p (r ^^^ t) ++ cols p (r ^^^ z)
  js.map (fun j => row (p/2) (dual p u) j vs)

def hits (v : Nat) (ws : List Nat) : Bool :=
  ws.any (fun w => par (w &&& v) 3 == 1)

def passes (ws : List Nat) := (List.range 63).all (fun j => hits (j+1) ws)

theorem separates (ws : List Nat) (ok : passes ws = true)
    (v : Nat) (bound : v < 64)
    (miss : ∀ w ∈ ws, par (w &&& v) 3 ≠ 1) : v=0 := by
  cases v with
  | zero => rfl
  | succ j =>
    have found := (List.all_eq_true.mp ok) j (List.mem_range.mpr (by omega))
    obtain ⟨w,hw,eq⟩ := List.any_eq_true.mp found
    exact False.elim (miss w hw (of_decide_eq_true (by simpa using eq)))

def terminal (p : Nat) (x : Nat) : Nat :=
  let y := prod p x x
  let z := prod p y y
  let t := prod p x (y ^^^ prod p z z)
  let k := fun i => par (t &&& mask p i (p/8) &&& (((1 : Nat) <<< (p/2+1))-2)) 10
  k 1 + 2*k 3 + 4*k 9 + 8*k 27

def terminalSet (p : Nat) :=
  [terminal p (eta p 1),terminal p (basis p 1 ^^^ basis p 3),
   terminal p (basis p 1 ^^^ basis p 2)]

def logsOK (p : Nat) (js : List Nat) :=
  js.all (fun j => let u := 3^j%p
                   48 * min u (p-u) < p)

def check (p u c : Nat) (js ws : List Nat) :=
  logsOK p js && rows p u c js == ws && passes ws

theorem tA : terminalSet 1601 = [15,15,5] := by decide +kernel
theorem tB : terminalSet 1889 = [5,3,5] := by decide +kernel

theorem a0 : check 1601 invA 0 logsA [54,55,37,47,40,32] = true := by decide +kernel
theorem a1 : check 1601 invA 1 logsB [6,31,5,52,15,24] = true := by decide +kernel
theorem a2 : check 1601 invA 2 logsB [46,15,53,60,55,32] = true := by decide +kernel
theorem b0 : check 1889 invB 0 logsC [21,16,39,59,15,1] = true := by decide +kernel
theorem b1 : check 1889 invB 1 logsC [21,48,31,3,63,33] = true := by decide +kernel
theorem b2 : check 1889 invB 2 logsC [53,8,63,59,47,9] = true := by decide +kernel

#print axioms sizes
#print axioms inverses
#print axioms separates
#print axioms tA
#print axioms tB
#print axioms a0
#print axioms a1
#print axioms a2
#print axioms b0
#print axioms b1
#print axioms b2
end Granville.ZeroWindow
