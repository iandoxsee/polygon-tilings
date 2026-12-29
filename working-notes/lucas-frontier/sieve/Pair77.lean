import PairCore
/-! The affine version fails at 77. Check directly in the original row system. -/
namespace FirstPrimes.PairSpan

def support77 : List Nat :=
  [1,2,3,8,12,13,16,17,19,27,29,30,36,39,43,47,50,52,58,59,61,64,67,68,72,73,76]

def mix77 : List Nat := [20,31,64]

def cert77 : Bool :=
  support77.all (fun j => j < 77 && j.gcd 77 == 1) &&
  mix77.all (fun l => l < 77 && l.gcd 77 == 1 && inv 77 l % 11 == 5) &&
  (tests 7 11).all (fun t =>
    (support77.map (fun j => entry 20 j t)).sum % 2 ==
    (mix77.map (fun l => target 7 11 l t)).sum % 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem attainable77 : cert77 = true := by decide +kernel
#print axioms attainable77
end FirstPrimes.PairSpan
