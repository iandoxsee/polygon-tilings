import FirstPrimes.BuildPath

namespace FirstPrimes.WeightPath
open FirstPrimes.SquareCorrection FirstPrimes.TripleLift FirstPrimes.MobiusParity
open FirstPrimes.PathEight FirstPrimes.ColumnPath FirstPrimes.TransferBits FirstPrimes.BuildPath

def mob (k : ℕ) (ps : List ℕ) (f : ℕ → ℚ) :=
  altQ (primes ps) (fun z => f (k/z.natAbs)) 1

variable {k : ℕ} {ps : List ℕ}

theorem combine (k : ℕ) (ps : List ℕ) (a b : ℚ) (f g : ℕ → ℚ) :
    mob k ps (fun v => a * f v + b * g v) = a*mob k ps f + b*mob k ps g := by
  unfold mob
  generalize primes ps = xs
  generalize (1:ℤ) = x
  induction xs generalizing x with
  | nil => rfl
  | cons p xs ih =>
    rw [altQ,altQ,altQ,ih,ih]
    ring

theorem plus (k : ℕ) (ps : List ℕ) (f g : ℕ → ℚ) :
    mob k ps (fun v => f v + g v) = mob k ps f + mob k ps g := by
  simpa using combine k ps 1 1 f g

theorem times (k : ℕ) (ps : List ℕ) (a : ℚ) (f : ℕ → ℚ) :
    mob k ps (fun v => a * f v) = a*mob k ps f := by
  simpa using combine k ps a 0 f f

theorem agree (l : Level k ps) {f g : ℕ → ℚ} (e : ∀ v : ℕ, 0 < v → v ∣ k → f v = g v) :
    mob k ps f = mob k ps g := by
  have h : OnCube (fun z => f (k/z.natAbs) = g (k/z.natAbs)) (primes ps) 1 := by
    apply support l.pos (by simpa using l.dvd') (by decide) l.pos'
    intro z v hv eq
    have ez := congrArg Int.natAbs eq
    simp only [Int.natAbs_natCast,Int.natAbs_mul] at ez
    have hz : 0 < z.natAbs := Nat.pos_of_ne_zero (by
      intro he;rw [he,zero_mul] at ez;exact l.pos.ne' ez)
    rw [show k/z.natAbs=v by rw [ez,Nat.mul_div_cancel_left _ hz]]
    exact e v hv (ez ▸ dvd_mul_left _ _)
  unfold mob
  clear e
  generalize primes ps = xs at *
  generalize (1:ℤ) = x at *
  induction xs generalizing x with
  | nil => exact h
  | cons p xs ih =>
    obtain ⟨h0,h1⟩ := h
    rw [altQ,altQ,ih _ h0,ih _ h1]

theorem moment (l : Level k ps) (n : ℕ) :
    ∃ z : ℤ, mob k ps (fun v => (v.gcd n : ℚ)^2) = 64*(z:ℚ) := by
  obtain ⟨z,hz⟩ := correction l n
  have cast (xs : List ℤ) (x : ℤ) :
      altQ xs (fun z => ((k/z.natAbs).gcd n : ℚ)^2) x = (alt xs (entry k n) x : ℚ) := by
    induction xs generalizing x with
    | nil => simp [alt,altQ,entry,G]
    | cons p xs ih => rw [alt,altQ,ih,ih,Int.cast_sub]
  exact ⟨z,by rw [mob,cast,hz];push_cast;rfl⟩

def interior : Col → List Col → ℕ → ℚ
  | _, [], _ => 0
  | _, [_], _ => 0
  | a, b::c::cs, v =>
    det a c * ((v.gcd b.2.natAbs : ℚ)^2-(v:ℚ)^2) + interior b (c::cs) v

theorem correction64 (l : Level k ps) (a : Col) (bs : List Col) :
    ∃ z : ℤ, mob k ps (interior a bs) = 64*(z:ℚ) := by
  induction bs generalizing a with
  | nil =>
    exact ⟨0,by simpa [interior] using times k ps 0 (fun _ => 0)⟩
  | cons b bs ih =>
    cases bs with
    | nil => exact ⟨0,by simpa [interior] using times k ps 0 (fun _ => 0)⟩
    | cons c cs =>
      obtain ⟨z,h⟩ := ih b
      obtain ⟨x,hx⟩ := moment l b.2.natAbs
      obtain ⟨y,hy⟩ := moment l 0
      simp only [Nat.gcd_zero_right] at hy
      refine ⟨det a c * (x-y)+z,?_⟩
      have r := combine k ps 1 (-1) (fun v => (v.gcd b.2.natAbs:ℚ)^2) (fun v => (v:ℚ)^2)
      simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at r
      rw [show interior a (b::c::cs) = (fun v : ℕ => (det a c : ℚ) *
          ((v.gcd b.2.natAbs : ℚ)^2-(v:ℚ)^2) + interior b (c::cs) v) from funext (fun _ => rfl),
          plus,times,r,hx,hy,h]
      push_cast
      ring

def raw (v : ℕ) : Col → List Col → ℚ
  | _, [] => 0
  | a, b::bs => D v a.2 b.2 + raw v b bs

theorem total (k : ℕ) (ps : List ℕ) (a : Col) (bs : List Col) :
    mob k ps (fun v => raw v a bs) = Y k ps a bs := by
  induction bs generalizing a with
  | nil => simpa [raw,Y] using times k ps 0 (fun _ => 0)
  | cons b bs ih =>
    simp only [raw,Y]
    rw [plus,ih]
    rfl

end FirstPrimes.WeightPath
