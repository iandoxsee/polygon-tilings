/-! Executable part of the three-divisor test. Only Lean's core library
is needed for this file. See PairSpan for the proof that rejection is sound. -/
namespace FirstPrimes.PairSpan
abbrev Row := Nat × Nat
abbrev Test := Nat × Nat

@[specialize] def packFrom (f : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * packFrom f (i+1) n + (f i).toNat

def pack (f : Nat → Bool) (n : Nat) := packFrom f 0 n

def cancel (p r : Row) : Row :=
  if r.1.testBit p.1.log2 then (r.1 ^^^ p.1,r.2 ^^^ p.2) else r

def reject : Nat → List Row → List Nat
  | 0, _ => []
  | _+1, [] => []
  | n+1, p::rs =>
    if p.1 = 0 then p.2 :: reject n rs
    else reject n (rs.map (cancel p))

/-- Code 0 and m are the two orientations when h=m.
Codes 0<l<m coprime to m stand for h=mL, L>1, L ≡ l mod m. -/
def code (m l : Nat) : Bool :=
  (l == 0) || (l == m) || (l.gcd m == 1)

def high (d v : Nat) : Nat := if 2*(v%d)>d then 1 else 0
def scan (d u : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if (n*u)%d == 1 then n else scan d u n

def inv (d u : Nat) := scan d u d
def piece (m l d u v : Nat) : Nat :=
  if (l == 0 || l == m) && d == m then
    let z := inv v u
    if l == 0 then high v (v+1-z) else high v (z+v-1)
  else
    let b := (m/d)*(if l == 0 || l == m then 1 else l)
    high v (inv v (b*u)) + high v (inv v b)

def target (p s l : Nat) (t : Test) : Nat :=
  let f := piece (p*s) l t.1 t.2
  if t.1 == p*s then f p + f s + f (p*s) else f t.1

def entry (a j : Nat) (t : Test) : Nat :=
  let (d,u) := t
  ((u-1)*j+a)/d + u*j/d + j/d + a/d

def tests (p s : Nat) : List Test :=
  [p,s,p*s].flatMap fun d =>
    ((List.range d).filter fun u => u > 1 && u.gcd d == 1).map fun u => (d,u)

def rhs (p s : Nat) (t : Test) :=
  pack (fun l => target p s l t % 2 == 1) (p*s+1)

def lhs (m a : Nat) (t : Test) :=
  pack (fun j => j.gcd m == 1 && entry a j t % 2 == 1) m

def build (p s : Nat) :=
  (tests p s).map fun t => (t,rhs p s t)

def rowsAt (m a : Nat) (base : List (Test × Nat)) :=
  base.map fun z => (lhs m a z.1,z.2)

def check (p s : Nat) : Bool :=
  let m := p*s
  let base := build p s
  let ls := (List.range (m+1)).filter (code m)
  (List.range m).all fun a =>
    let rows := rowsAt m a base
    let ws := reject rows.length rows
    ls.all fun l => ws.any fun w => w.testBit l

end FirstPrimes.PairSpan
