import FirstPrimes.DoubleCorr

namespace FirstPrimes.PeriodDifference
open FirstPrimes.DoubleCorr FirstPrimes.PeriodBridge FirstPrimes.DedekindEval
open FirstPrimes.WeightPath FirstPrimes.TransferBits FirstPrimes.MobiusParity
open FirstPrimes.TripleLift FirstPrimes.ColumnPath FirstPrimes.PathEight

variable {n k c : ℕ} [NeZero n] {ps : List ℕ}

omit [NeZero n] in
theorem copTwo (o : Odd n) : Nat.Coprime 2 n :=
  Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨s,hs⟩ := o;omega)

theorem inverted (o : Odd n) (m : ℕ) (hm : 0 < m) (co : m.Coprime n) :
    12*(n:ℚ)^2*(ded n m - 2*ded n (2*m) + ded n (4*m)) =
      n*((n:ℚ)^2+1)/(4*m)+n*m+24*(B n (2*m):ℚ) := by
  have hn := NeZero.pos n
  have t := copTwo o
  have g := second o m
  rw [invert m n hm hn co,invert (2*m) n (by positivity) hn (t.mul_left co),
    invert (4*m) n (by positivity) hn (by rw [show 4=2*2 by decide];exact (t.mul_left t).mul_left co)]
  push_cast at *
  rw [show 24*(B n (2*m):ℚ) = -(12*(n:ℚ)^2*(ded m n - 2*ded (2*(m:ℤ)) n + ded (4*(m:ℤ)) n)) by linear_combination g]
  field_simp
  ring

def leaf (n c v : ℕ) [NeZero n] : ℤ :=
  v*B n (2*↑(c/v:ℕ))

theorem local_diff (o : Odd n) (hc : 0 < c) (co : c.Coprime n) (v : ℕ)
    (hv : 0 < v) (dv : v ∣ c) :
    -12*(n:ℚ)^2*(endpoint (n,c) v - 2*endpoint (n,↑(2*c:ℕ)) v + endpoint (n,↑(4*c:ℕ)) v) =
      (v:ℚ)^2*(n*c+24*B n (2*c)) - n*c - 24*leaf n c v := by
  obtain ⟨m,rfl⟩ := dv
  have hm := Nat.pos_of_mul_pos_left hc
  have r := inverted o m hm (Nat.coprime_mul_iff_left.mp co).2
  have s := inverted o _ hc co
  simp only [endpoint,Int.toNat_natCast,leaf,mul_left_comm 2 v m,mul_left_comm 4 v m,
    Nat.mul_div_cancel_left _ hv]
  push_cast at *
  rw [mul_left_comm 2 v m,mul_left_comm 4 v m] at s
  field_simp at r s
  apply mul_left_cancel₀ (show (4:ℚ)*m ≠ 0 by positivity)
  linear_combination -v*r + v*s

theorem constant_zero (l : Level k ps) (a : ℚ) : mob k ps (fun _ => a) = 0 := by
  have eq (xs : List ℤ) (x y : ℤ) :
      altQ xs (fun _ => a) x = altQ xs (fun _ => a) y := by
    induction xs generalizing x y with
    | nil => rfl
    | cons p xs ih => rw [altQ,altQ,ih x y,ih (p*x) (p*y)]
  have len := l.len
  cases ps with
  | nil => simp at len
  | cons p ps => exact sub_eq_zero.mpr (eq _ _ _)

def E (k : ℕ) (ps : List ℕ) (n c : ℕ) [NeZero n] :=
  alt (primes ps) (fun z => leaf n c (k/z.natAbs)) 1

theorem difference (l : Level k ps) (o : Odd n) (hc : 0 < c) (co : c.Coprime n)
    (dv : k ∣ c) :
    ∃ z : ℤ, (n:ℚ)^2*(period k ps (n,c)-period k ps (n,↑(2*c:ℕ))) =
      64*(z:ℚ)-24*E k ps n c := by
  have edge (a : ℕ) : half (n,a) = ((n:ℤ),(↑(2*a:ℕ):ℤ)) := by
    have t : ColumnPath.flip (n,a) = true := by
      obtain ⟨s,hs⟩ := o
      simp [ColumnPath.flip];omega
    simp [half,t]
  have cast (xs : List ℤ) (x : ℤ) :
      altQ xs (fun z => (leaf n c (k/z.natAbs):ℚ)) x =
        (alt xs (fun z => leaf n c (k/z.natAbs)) x : ℚ) := by
    induction xs generalizing x with
    | nil => rfl
    | cons p xs ih => rw [alt,altQ,ih,ih,Int.cast_sub]
  have ce : mob k ps (fun v => (leaf n c v:ℚ)) = (E k ps n c:ℚ) := cast _ _
  obtain ⟨z,hz⟩ := moment l 0
  simp only [Nat.gcd_zero_right] at hz
  let A : ℚ := (n:ℚ)*c+24*B n (2*c)
  have a := agree l
    (f:=fun v => (-12*(n:ℚ)^2)*(endpoint (n,c) v + (-2)*endpoint (n,↑(2*c:ℕ)) v + endpoint (n,↑(4*c:ℕ)) v))
    (g:=fun v => A*(v:ℚ)^2 + (-(n:ℚ)*c) + (-24)*(leaf n c v:ℚ))
    (fun v hv d => by unfold A;linear_combination local_diff o hc co v hv (dvd_trans d dv))
  rw [times,plus,plus,times,plus,plus,times,times,constant_zero l,times,hz,ce] at a
  refine ⟨z*(n*c+24*B n (2*c)),?_⟩
  rw [period,period,edge,edge,show 2*(2*c) = 4*c by ring]
  unfold R
  simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast]
  unfold A at a
  linear_combination a

end FirstPrimes.PeriodDifference
