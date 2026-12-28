import FirstPrimes.PathEight

namespace FirstPrimes.ColumnPath
open FirstPrimes.PathCancel FirstPrimes.PathEight FirstPrimes.DirectMove
open FirstPrimes.TripleLift FirstPrimes.TransferBits FirstPrimes.LeafParity

abbrev Col := ℤ × ℤ

def det (a b : Col) := a.1*b.2-b.1*a.2
def flip (a : Col) : Bool := decide (a.1%2=1)
def half (a : Col) : Col := if flip a then (a.1,2*a.2) else (a.1/2,a.2)

def Chain (K : ℕ) : Col → List Col → Prop
  | a, [] => (K:ℤ) ∣ a.2
  | a, b::bs => det a b = 1 ∧ flip b = !(flip a) ∧ 0 < b.2 ∧ Chain K b bs

theorem half_det (a b : Col) (e : det a b = 1) (p : flip b = !(flip a)) :
    det (half a) (half b) = 1 := by
  unfold half
  rw [p]
  cases h : flip a
  · simp only [Bool.not_false,if_true,Bool.false_eq_true,if_false,det]
    have he : a.1/2*2=a.1 := by simp [flip] at h;omega
    rw [← mul_assoc,he]
    exact e
  · simp only [Bool.not_true,if_true,Bool.false_eq_true,if_false,det]
    rw [h] at p
    have he : b.1/2*2=b.1 := by simp [flip] at p;omega
    rw [← mul_assoc,he]
    exact e

theorem adjacent (a b : Col) (e : det a b = 1) (k : ℕ) : Prim k a.2 b.2 := by
  intro p pp _ ha hb
  have d : (p:ℤ) ∣ det a b := dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)
  rw [e] at d
  exact pp.not_dvd_one (by simpa using Int.natCast_dvd.mp d)

theorem three_columns (a b c : Col) (e : det a b = 1) (g : det b c = 1)
    (ha : 0 ≤ a.2) (hb : 0 < b.2) (hc : 0 < c.2) :
    ∃ m : ℕ, a.2+c.2 = m*b.2 := by
  have eq : a.2+c.2 = det a c*b.2 := by
    unfold det at *
    linear_combination -c.2*e - a.2*g
  have d : 0 ≤ det a c := nonneg_of_mul_nonneg_left (eq ▸ add_nonneg ha hc.le) hb
  exact ⟨(det a c).toNat,by rw [Int.toNat_of_nonneg d,eq]⟩

variable {k : ℕ} {ps : List ℕ}

theorem valid (a : Col) (bs : List Col) (ha : 0 ≤ a.2) (ok : Chain k a bs) :
    Valid k a.2 (bs.map Prod.snd) := by
  induction bs generalizing a with
  | nil => exact ok
  | cons b bs ih =>
    obtain ⟨e,_,hb,r⟩ := ok
    refine ⟨adjacent a b e k,ih b hb.le r,?_⟩
    cases bs with
    | nil => simp
    | cons c cs =>
      intro x xs eq
      have h := (List.cons.inj eq).1
      rw [← h]
      exact three_columns a b c e r.1 ha hb r.2.2.1

theorem sym (k : ℕ) (ps : List ℕ) (x y : ℤ) : T k ps x y = T k ps y x := by
  unfold T
  rw [show (fun z : ℤ => D (k/z.natAbs) x y) = (fun z : ℤ => D (k/z.natAbs) y x)
    from funext (fun _ => symmetry _ _ _)]

def Y (k : ℕ) (ps : List ℕ) : Col → List Col → ℚ
  | _, [] => 0
  | a, b::bs => T k ps a.2 b.2 + Y k ps b bs

theorem difference {K : ℕ} (a : Col) (bs : List Col) (ok : Chain K a bs) :
    diff k ps (flip a) a.2 (bs.map Prod.snd) =
      Y k ps a bs - Y k ps (half a) (bs.map half) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have r := ih b ok.2.2.2
    unfold diff at *
    rw [List.map_cons,path,path,List.map_cons,Y,Y,← ok.2.1]
    have e : edge (T k ps) (flip a) a.2 b.2 = T k ps a.2 b.2 := by
      cases flip a
      · rfl
      · exact sym _ _ _ _
    have g : edge (fun x y => T k ps x (2*y)) (flip a) a.2 b.2 =
        T k ps (half a).2 (half b).2 := by
      unfold half
      rw [ok.2.1]
      cases flip a
      · rfl
      · exact sym _ _ _ _
    rw [e,g]
    linear_combination r

end FirstPrimes.ColumnPath
