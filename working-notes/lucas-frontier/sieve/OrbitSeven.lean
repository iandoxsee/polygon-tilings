import OrbitCertificate

/-! The three positions of a seventh-term test. Each eligible prime
acts as one of the two nonidentity rotations. Two coincident rotations
are used for detecting a possible old prime. -/

namespace FirstPrimes.OddOrbit.Seven
open FirstPrimes.Lucas

def position (a : ZMod 7) : Fin 3 :=
  if a = 2 ∨ a = 5 then 1 else if a = 3 ∨ a = 4 then 2 else 0

def tag (j : ℕ) : Fin 3 := position j

def classOK (a : ZMod 7) : Prop := a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5

instance (a : ZMod 7) : Decidable (classOK a) := by unfold classOK; infer_instance

def word (x : Fin 3) : Bool := decide (x = 0)

def rotate (i : Fin 4) (x : Fin 3) : Fin 3 :=
  x + (if i = 3 then 0 else if i = 2 then 2 else 1)

def test (i : Fin 4) : ℕ :=
  if i = 0 then 97 else if i = 1 then 281 else if i = 2 then 41 else 113

set_option maxRecDepth 4096 in
instance testPrime (i : Fin 4) : Fact (test i).Prime :=
  ⟨(show ∀ j, (test j).Prime by decide) i⟩

/-- Eligible rational primes. A prime with identical characters in both
duplicate tests is retained if every character is positive. -/
def allowed (p : ℕ) : Prop :=
  classOK p ∧ ((∀ i, legendreSym (test i) p = 1) ∨ legendreSym (test 0) p ≠ legendreSym (test 1) p)

def step (p : ℕ) (x : Fin 3) : Fin 3 := x + tag p

private theorem support {p : ℕ} (h : classOK p) :
    ContainsStep (fun x : Fin 3 => x+1) (step p) := by
  have h' := (show ∀ a : ZMod 7, classOK a → position a = 1 ∨ position a = 2 by decide) p h
  change tag p = 1 ∨ tag p = 2 at h'
  rcases h' with he|he
  · refine ⟨0,?_⟩
    unfold step
    rw [he]
    rfl
  refine ⟨1,?_⟩
  unfold step
  rw [he]
  exact funext (by decide)

private theorem mul_tag {p j : ℕ} (hp : classOK p) (hj : (j : ZMod 7) ≠ 0) :
    (↑(p*j) : ZMod 7) ≠ 0 ∧ tag (p*j) = step p (tag j) := by
  unfold step tag
  rw [Nat.cast_mul]
  exact (show ∀ a b : ZMod 7, classOK a → b ≠ 0 →
    a*b ≠ 0 ∧ position (a*b) = position b + position a by decide) _ _ hp hj

/-- Reduce the global claim to the four input rows. -/
theorem seven_from_rows {n : ℕ} {P Q : ℤ} (hn : 2<n) (cop : IsCoprime P (-Q))
    (hpr : ∀ p : ℕ, p.Prime → p ∣ n → allowed p)
    (hrow : ∀ i, ∃ c b, ∀ j : ℕ, (j : ZMod 7) ≠ 0 → legendreSym (test i) (U P (-Q) j) =
      sign (word (rotate i (tag j))) * sign c * sign b ^ j) :
    ∃ p, OddAt P (-Q) p n := by
  have ho : OddPeriod (fun x : Fin 3 => x+1) := ⟨1,by decide⟩
  have hf : ¬ Invariant (fun x : Fin 3 => x+1) word := by unfold Invariant; decide
  have hvalid (j : ℕ) (hj : j ∣ n) : (j : ZMod 7) ≠ 0 := by
    intro he
    have h7 : 7 ∣ j := Nat.dvd_of_mod_eq_zero (by
      have h := congrArg ZMod.val he
      rw [ZMod.val_natCast] at h
      exact h)
    have h0 := (hpr 7 (by decide) (h7.trans hj)).1
    exact (show ¬classOK (7:ℕ) by decide) h0
  refine certified hn cop ho hf step tag (fun j => (j : ZMod 7) ≠ 0)
    hvalid (fun p hp hd => support (hpr p hp hd).1)
    (fun p hp hd j hj => mul_tag (hpr p hp hd).1 hj)
    rotate test (by decide) ?_ (by decide) hrow ?_
  · intro i p _ _ x
    unfold step rotate
    exact add_right_comm _ _ _
  intro q hq
  rcases hq.1 with he|⟨hp,_,hd⟩
  · left; intro i; simp [he]
  rcases (hpr q hp hd).2 with he|he
  · exact .inl he
  exact .inr ⟨0,1,rfl,he⟩

variable {l : ℕ} [Fact l.Prime] {P Q : ℤ}

private theorem shifted (h : ((U P (-Q) 7 : ℤ) : ZMod l) = 0) (j : ℕ) :
    ((U P (-Q) (j+7) : ℤ) : ZMod l) =
      ((U P (-Q) 8 : ℤ) : ZMod l) * ((U P (-Q) j : ℤ) : ZMod l) := by
  induction j using Nat.twoStepInduction with
  | zero => rw [U.eq_1,Int.cast_zero,mul_zero];exact h
  | one => rw [U.eq_2,Int.cast_one,mul_one]
  | more j hj hj' =>
    have h1 : j+1+7 = j+7+1 := by omega
    rw [h1] at hj'
    rw [show j+2+7 = j+7+2 by omega, U.eq_3 P (-Q) (j+7), U.eq_3 P (-Q) j]
    simp only [Nat.succ_eq_add_one,Int.cast_add,Int.cast_mul,hj,hj']
    ring

/-- Checking the six nonzero classes, U₇ and U₈ suffices for a whole row. -/
theorem extend_row (i : Fin 4) (b c : Bool)
    (h7 : ((U P (-Q) 7 : ℤ) : ZMod l) = 0)
    (h8 : legendreSym l (U P (-Q) 8) = sign b)
    (hbase : ∀ j : ℕ, 0<j → j<7 → legendreSym l (U P (-Q) j) =
      sign (word (rotate i (tag j))) * sign c * sign b ^ j) :
    ∀ j : ℕ, (j : ZMod 7) ≠ 0 → legendreSym l (U P (-Q) j) =
      sign (word (rotate i (tag j))) * sign c * sign b ^ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases small : j < 7
    · apply hbase j _ small
      by_contra! he
      exact hj (by rw [show j=0 by omega];rfl)
    let k := j-7
    have he : j = k+7 := by unfold k;omega
    have hcast : ((k+7:ℕ):ZMod 7) = (k:ZMod 7) := by
      rw [Nat.cast_add,show ((7:ℕ):ZMod 7) = 0 by decide,add_zero]
    rw [he,hcast] at hj
    have hk := ih k (by omega) hj
    have hw : legendreSym l (U P (-Q) (k+7)) =
        legendreSym l (U P (-Q) 8 * U P (-Q) k) := by
      unfold legendreSym
      rw [Int.cast_mul,shifted h7]
    have ht : tag (k+7) = tag k := by unfold tag;rw [hcast]
    have hb : sign b ^ 7 = sign b := by cases b <;> decide
    rw [he,hw,legendreSym.mul,h8,hk,ht,pow_add,hb]
    ring

end FirstPrimes.OddOrbit.Seven
