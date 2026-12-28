import FirstPrimes.EndpointLaw

namespace FirstPrimes.PathTen
open FirstPrimes.ColumnPath FirstPrimes.BuildPath FirstPrimes.EndpointLaw
open FirstPrimes.PeriodBridge FirstPrimes.WeightPath FirstPrimes.TripleLift

/-- Positive denominators after the initial column. No alternation is required. -/
def Regular : Col → List Col → Prop
  | _, [] => True
  | a, b::bs => det a b = 1 ∧ 0 < b.2 ∧ Regular b bs

def last (v : ℕ) : Col → Col → List Col → ℚ
  | a, b, [] => value v b + (a.2:ℚ)/b.2*errorTerm v b
  | _, b, c::cs => last v b c cs

theorem join (a b c : Col) (e : det a b = 1) (g : det b c = 1) (p : 0 < b.2) :
    (a.2:ℚ)/b.2 + (c.2:ℚ)/b.2 = det a c := by
  have h : a.2+c.2 = det a c*b.2 := by
    unfold det at *
    linear_combination -c.2*e - a.2*g
  have hp : (0:ℚ) < b.2 := by exact_mod_cast p
  rw [← add_div,div_eq_iff hp.ne']
  exact_mod_cast h

theorem tail (v : ℕ) (hv : 0 < v) (a b : Col) (bs : List Col) (r : Regular a (b::bs)) :
    12*raw v b bs = last v a b bs - value v b + 3*v*((v:ℚ)-1)*bs.length +
      interior a (b::bs) v - (a.2:ℚ)/b.2*errorTerm v b := by
  induction bs generalizing a b with
  | nil =>
    simp only [raw,last,List.length_nil,Nat.cast_zero,interior]
    ring
  | cons c cs ih =>
    have h := ih b c r.2.2
    have e := step b c v hv r.2.1 r.2.2.2.1 r.2.2.1
    have j := join a b c r.1 r.2.2.1 r.2.1
    rw [raw,last,List.length_cons,Nat.cast_add,Nat.cast_one,interior]
    unfold errorTerm at *
    linear_combination h + e + ((v.gcd b.2.natAbs:ℚ)^2 - (v:ℚ)^2)*j

theorem formula (v : ℕ) (hv : 0 < v) (b : Col) (bs : List Col) (r : Regular start (b::bs)) :
    12*raw v start (b::bs) = last v start b bs + 3*v*((v:ℚ)-1)*bs.length +
      interior start (b::bs) v := by
  have e : b.2=1 := by simpa [det,start] using r.1
  have z : value v b = 0 := by simp [value,e,ded,D,SawMove.A]
  have h := tail v hv start b bs r
  have f : D v start.2 b.2 = 0 := by simp [start,D,SawMove.A]
  rw [raw,f,zero_add,h,z,show start.2=0 by rfl]
  simp

theorem final_value (v : ℕ) (hv : 0 < v) (a z : Col) (xs : List Col)
    (r : Regular a (xs ++ [z])) (dv : (v:ℤ) ∣ z.2) (b : Col) (bs : List Col)
    (eq : xs ++ [z] = b::bs) : last v a b bs = 12*endpoint z v := by
  induction xs generalizing a b bs with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨e,g⟩ := finish z v hv r.2.1 dv
    rw [last,g,e,mul_zero,add_zero]
  | cons c cs ih =>
    simp only [List.cons_append,List.cons.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    cases h : cs ++ [z] with
    | nil => simp at h
    | cons d ds => exact ih c r.2.2 d ds h

theorem ten (k : ℕ) (a : Col) (pre : List Col)
    (ok : Regular start (pre ++ [a])) (d : (k:ℤ) ∣ a.2) : Ten k a pre := by
  intro v hv vk
  have dv := dvd_trans (Int.natCast_dvd_natCast.mpr vk) d
  cases eq : pre ++ [a] with
  | nil => simp at eq
  | cons b bs =>
    have e := formula v hv b bs (eq ▸ ok)
    have le : bs.length = pre.length := by
      have h := congrArg List.length eq
      simpa using h.symm
    rw [e,le,final_value v hv start a pre ok dv b bs eq]

end FirstPrimes.PathTen
