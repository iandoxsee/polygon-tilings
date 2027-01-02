import Profile41

namespace Granville.Tree42
open Profile41
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

/-- A superset of the primes in increasing order. -/
def wheel (a : ℕ) : ℕ :=
  if a=0 then 2 else if a=1 then 3 else if a%2=0 then 3*a-1 else 3*a-2

def floorList (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | r+1 => wheel a :: floorList (a+1) r

/-- Tenths of a natural log upper bound. -/
def lg (a : ℕ) : ℕ := if a≤1 then 0 else 7*(a.log2+1)

def ph (ps : List ℕ) : ℕ := (ps.map (·-1)).prod

def test (realCase : Bool) (H n W t : ℕ) (pre suf : List ℕ) : Bool :=
  let m := pre.prod
  let k := suf.prod
  30 ≤ k && if realCase then
    let f := ph pre
    H*10000*f*ph suf > H*f*(6761*k+101500)+3*(10150*f*(55+lg (m/m.gcd 30))+1000*(W*t+lg n))
  else
    let L := (suf.map fun q => k/q).sum
    H*k*119*k > H*(11000+k*((if m=1 then 1500 else 1000)+500*L))+
       3*k*(100*lg (m/m.gcd 6)+8000+350*suf.length)

/-- Test only splits inside the fixed part. H is three times the
    minimum height. At a terminal node the sharp real loss is available. -/
def passes (fixed rest : List ℕ) (H : ℕ) (sharp : Bool) : Bool :=
  let ps := fixed ++ rest
  let n := ps.prod
  let W := 2^(ps.length-1)
  let t := if sharp then
    if ps.headD 0=2 then max 7 ((lg ((ps.drop 1).headD 0)+3)/4) else lg (ps.headD 0)
    else lg n
  let someCut := fun c => (List.range (fixed.length+1)).any fun j =>
      test c H n W t (fixed.take j) (fixed.drop j ++ rest)
  someCut false && someCut true

def leaf (ps : List ℕ) : Bool :=
  let n := ps.prod
  n ≤ 1000 || n == 1050 || lastTwenty.contains n || passes ps [] 12 true

def scan : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | _+1, 0, _, ps => leaf ps
  | u+1, r+1, a, ps =>
      passes ps (floorList a (r+1)) 1 false ||
        (scan u r (a+1) (ps ++ [wheel a]) && scan u (r+1) (a+1) ps)

theorem rows : ∀ r : Fin 10, scan 260 r.val 0 [] = true := by decide +kernel

end Granville.Tree42
