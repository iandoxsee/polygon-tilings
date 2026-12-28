import FirstPrimes.ExceptionalEnd

namespace FirstPrimes.PathCancel
open FirstPrimes.Adjacent FirstPrimes.LeafParity FirstPrimes.VanishingBridge
open FirstPrimes.FourTerm FirstPrimes.ResidueMoves FirstPrimes.TransferBits

/-- Denominator data after alternating the numerator parities.
The leading denominator is kept separate. -/
def Valid (K : ℕ) : ℤ → List ℤ → Prop
  | a, [] => (K:ℤ) ∣ a
  | a, b::bs => Prim K a b ∧ Valid K b bs ∧
      ∀ c cs, bs = c::cs → ∃ m : ℕ, a+c = m*b

def edge {α : Type} (H : ℤ → ℤ → α) (flip : Bool) (a b : ℤ) :=
  if flip then H b a else H a b

def path {α : Type} [Add α] [Zero α] (H : ℤ → ℤ → α) : Bool → ℤ → List ℤ → α
  | _, _, [] => 0
  | f, a, b::bs => edge H f a b + path H (!f) b bs

variable {k : ℕ} {ps : List ℕ} {H : ℤ → ℤ → Bit}

structure Rules (k : ℕ) (H : ℤ → ℤ → Bit) : Prop where
  law : Laws H
  per : ∀ a b t : ℤ, H a (b+t*k) = H a b
  axis : ∀ a b : ℤ, (k:ℤ) ∣ a → H a b = 0
  off : ∀ a b : ℤ, a%3 ≠ 0 → b%3 ≠ 0 → H a b = 0

theorem ends (r : Rules k H) (f : Bool) (a b : ℤ) (ha : (k:ℤ) ∣ a) :
    edge H f a b = 0 ∧ edge H (!f) b a = 0 := by
  have l := r.axis a b ha
  have u : H b a = 0 := (r.law.swap _ _).trans (r.axis _ _ (dvd_mul_of_dvd_right ha _))
  cases f <;> simp [edge,l,u]

theorem neighbors (r : Rules k H) (o : Odd k) (f : Bool) (a b c : ℤ)
    (ha : a%3 ≠ 0) (hb : b%3 = 0) (m : ℕ) (eq : a+c = m*b) :
    edge H f a b = edge H (!f) b c := by
  have step (x : ℤ) (hx : x%3 ≠ 0) := ThreeVanishing.interior H k
    (by obtain ⟨s,hs⟩ := o;omega) r.per r.law.swap r.law.four r.off b x hb hx
  have walk (n : ℕ) : H a b = H (n*b-a) b ∧ H b a = H b (n*b-a) := by
    induction n with
    | zero => simp [r.law.neg,r.law.neg_right]
    | succ n ih =>
      have h : ((n:ℤ)*b-a)%3 ≠ 0 := by
        rw [Int.sub_emod,Int.mul_emod,hb,mul_zero]
        omega
      obtain ⟨u,v⟩ := step _ h
      rw [Nat.cast_succ,show ((n:ℤ)+1)*b-a = b+(n*b-a) by ring]
      exact ⟨ih.1.trans v,ih.2.trans u⟩
  have h := walk m
  rw [← eq,add_sub_cancel_left] at h
  cases f
  · exact h.1
  · exact h.2

theorem tail (r : Rules k H) (o : Odd k) (three : 3 ∣ k) (f : Bool)
    (a b : ℤ) (bs : List ℤ) (ok : Valid k a (b::bs)) :
    path H f a (b::bs) = if a%3 = 0 then edge H f a b else 0 := by
  induction bs generalizing f a b with
  | nil =>
    rw [path,path,add_zero]
    have h := (ends r (!f) b a ok.2.1).2
    simp only [Bool.not_not] at h
    simp [h]
  | cons c cs ih =>
    rw [path,ih (!f) b c ok.2.1]
    by_cases h : b%3=0
    · have ha : a%3 ≠ 0 := fun e => ok.1 3 Nat.prime_three three
        (Int.dvd_iff_emod_eq_zero.mpr e) (Int.dvd_iff_emod_eq_zero.mpr h)
      obtain ⟨m,eq⟩ := ok.2.2 c cs rfl
      rw [if_pos h,if_neg ha,neighbors r o f a b c ha h m eq]
      exact (show ∀ x : Bit, x+x=0 by decide) _
    rw [if_neg h,add_zero]
    split
    · rfl
    · rename_i ha
      cases f <;> simp [edge,r.off _ _ ha h,r.off _ _ h ha]

theorem cancel (r : Rules k H) (o : Odd k) (three : 3 ∣ k) (f : Bool)
    (a : ℤ) (bs : List ℤ) (first : (k:ℤ) ∣ a) (ok : Valid k a bs) :
    path H f a bs = 0 := by
  cases bs with
  | nil => rfl
  | cons b bs => rw [tail r o three f a b bs ok,(ends r f a b first).1,ite_self]

theorem rules (l : Level k ps) (up : Level (3*k) ps) (cover : Covers (3*k) ps)
    (off : ∀ a b : ℤ, a%3 ≠ 0 → b%3 ≠ 0 → compareThree k ps a b = 0) :
    Rules (3*k) (compareThree k ps) := by
  refine ⟨paired_laws l up,?_,?_,off⟩
  · intro a b t
    apply (both l up cover).eq (Int.ModEq.refl _)
    rw [Int.modEq_iff_dvd,show b-(b+t*↑(3*k:ℕ)) = -(t*↑(3*k:ℕ)) by ring,dvd_neg]
    exact dvd_mul_left _ _
  · intro a b ha
    have e : a ≡ 0 [ZMOD (↑(3*k:ℕ):ℤ)] := by rw [Int.modEq_iff_dvd,zero_sub,dvd_neg];exact ha
    rw [(both l up cover).eq e (Int.ModEq.refl b),compareThree,zero_left up,zero_left l,zero_add]

end FirstPrimes.PathCancel
