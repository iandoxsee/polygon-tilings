import Std

/-! Optimal colorings of the actual index vectors at the cyclic group of order 3^k.
Natural representatives are used throughout, with periodicity proved below. -/
namespace Reachable

def label : Nat → Nat → Nat × Bool
  | 0, _ => (0, false)
  | k+1, a => if a % 3 = 0 then label k (a / 3)
               else (k+1, decide (a % 3 = 1))

theorem periodic (k a : Nat) : label k (a % 3^k) = label k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ', label, label, Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, ih]

theorem level_bound (k a : Nat) : (label k a).1 ≤ k := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [label]
    split
    · exact Nat.le_succ_of_le (ih _)
    · exact Nat.le_refl _

theorem level_zero (k a : Nat) : (label k a).1 = 0 ↔ a % 3^k = 0 := by
  induction k generalizing a with
  | zero => simp [label, Nat.mod_one]
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mod_mul, label]
    split
    · rw [ih]; omega
    · change k+1 = 0 ↔ _; omega

theorem zero_label (k : Nat) : label k 0 = (0, false) := by
  induction k <;> simp_all [label]

private theorem distinct {k x y : Nat} (h : x % 3 ≠ y % 3) :
    label (k+1) x ≠ label (k+1) y := by
  have hx := level_bound k (x / 3)
  have hy := level_bound k (y / 3)
  rw [label, label]
  intro he
  split at he <;> split at he
  · omega
  · have v : (label k (x / 3)).1 = k+1 := congrArg Prod.fst he
    omega
  · have v : k+1 = (label k (y / 3)).1 := congrArg Prod.fst he
    omega
  · simp at he
    by_cases hw : x % 3 = 1
    · have := he.mp hw
      omega
    · have : y % 3 ≠ 1 := fun hy => hw (he.mpr hy)
      omega

theorem powers (k a j : Nat) (h : a % 3^k ≠ 0) :
    label k (j*a) ≠ label k ((j+1)*a) := by
  induction k generalizing a with
  | zero => simp [Nat.mod_one] at h
  | succ k ih =>
    by_cases e : a % 3 = 0
    · obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero e
      rw [Nat.pow_succ', Nat.mul_mod_mul_left] at h
      rw [Nat.mul_left_comm j 3, Nat.mul_left_comm (j+1) 3]
      have step (v : Nat) : label (k+1) (3*v) = label k v := by
        simp [label]
      rw [step, step]
      exact ih u (by omega)
    · apply distinct
      rw [Nat.add_mul, Nat.one_mul]
      omega

def recolor (f : Nat → Nat) (k a : Nat) : Nat × Bool :=
  (f (label k a).1, (label k a).2)

def hit (F : Nat → Nat × Bool) (a b : Nat) : Prop :=
  ((F a).1 ^^^ (F b).1) ≠ (F (a+b)).1 ∨
  ((F a).2 ^^ (F b).2) ≠ (F (a+b)).2

private theorem cancel {x y : Nat} (hy : y ≠ 0) : x ^^^ y ≠ x := by
  intro h
  have h' := congrArg (fun t => x ^^^ t) h
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h'
  contradiction

theorem pairs (f : Nat → Nat) (hf : ∀ i, f i = 0 ↔ i = 0)
    (k a b : Nat) (ha : a % 3^k ≠ 0) (hb : b % 3^k ≠ 0) :
    hit (recolor f k) a b := by
  induction k generalizing a b with
  | zero => simp [Nat.mod_one] at ha
  | succ k ih =>
    have nz (d : Nat) (hd : d % 3^(k+1) ≠ 0) :
        (recolor f (k+1) d).1 ≠ 0 := by
      unfold recolor
      simpa only [ne_eq, hf, level_zero] using hd
    have step (d : Nat) (hd : d % 3 ≠ 0) :
        (recolor f (k+1) d).1 = f (k+1) := by simp [recolor, label, hd]
    by_cases ea : a % 3 = 0
    · by_cases eb : b % 3 = 0
      · have hs : (a+b)/3 = a/3 + b/3 := by omega
        rw [Nat.pow_succ', Nat.mod_mul] at ha hb
        have hh := ih (a/3) (b/3) (by omega) (by omega)
        have ec : (a+b)%3 = 0 := by omega
        simpa only [hit, recolor, label, ea, eb, ec, if_true, hs] using hh
      · left
        rw [step b eb, step (a+b) (by omega), Nat.xor_comm]
        exact cancel (nz a ha)
    · by_cases eb : b % 3 = 0
      · left
        rw [step a ea, step (a+b) (by omega)]
        exact cancel (nz b hb)
      · by_cases ec : (a+b) % 3^(k+1) = 0
        · right
          have hu : (a+b) % 3 = 0 := by
            rw [Nat.pow_succ', Nat.mod_mul] at ec
            omega
          have hz : label (k+1) (a+b) = (0,false) := by
            rw [← periodic _ (a+b), ec, zero_label]
          simp only [recolor, hz]
          simp only [label, ea, eb,
            if_false]
          by_cases h : a % 3 = 1
          · have h' : b%3 ≠ 1 := by omega
            simp [h,h']
          · have h' : b%3 = 1 := by omega
            simp [h,h']
        · left
          rw [step a ea, step b eb, Nat.xor_self]
          exact Ne.symm (nz _ ec)


def flag (n : Nat) : Nat := if n = 0 then 0 else 1

theorem flag_zero (n : Nat) : flag n = 0 ↔ n = 0 := by
  unfold flag
  split <;> omega

def two (k : Nat) := recolor flag k

theorem two_bits (k a : Nat) : (two k a).1 < 2 := by
  unfold two recolor flag
  split <;> simp

theorem two_pairs (k a b : Nat) (ha : a % 3^k ≠ 0) (hb : b % 3^k ≠ 0) :
    hit (two k) a b := pairs flag flag_zero k a b ha hb

theorem two_prime (k a : Nat) (ha : a % 3^k ≠ 0) : two k a ≠ two k 0 := by
  have h : (two k a).1 ≠ 0 := by
    unfold two recolor
    simp only [ne_eq, flag_zero, level_zero]
    exact ha
  intro e
  rw [e] at h
  simp [two, recolor, zero_label, flag] at h

theorem two_square (k a : Nat) (ha : a % 3^k ≠ 0) : two k a ≠ two k (2*a) := by
  induction k generalizing a with
  | zero => simp [Nat.mod_one] at ha
  | succ k ih =>
    by_cases h : a % 3 = 0
    · rw [Nat.pow_succ', Nat.mod_mul] at ha
      have he : (2*a)%3 = 0 := by omega
      have hu : (2*a)/3 = 2*(a/3) := by omega
      simpa only [two, recolor, label, h, he, if_true, hu] using ih (a/3) (by omega)
    · have e := distinct (k := k) (x := a) (y := 2*a) (by omega)
      have he : (2*a)%3 ≠ 0 := by omega
      simp only [two, recolor, label, he, h, if_false, ne_eq,
        Prod.mk.injEq, true_and] at e ⊢
      exact e

theorem one_impossible (k : Nat) (f : Nat → Bool)
    (hp : ∀ a b, a % 3^(k+1) ≠ 0 → b % 3^(k+1) ≠ 0 →
      (f a ^^ f b) ≠ f (a+b))
    (hs : ∀ a, a % 3^(k+1) ≠ 0 → f a ≠ f (2*a)) : False := by
  have pos : 0 < 3^k := Nat.pow_pos (by decide)
  have e1 : 1 % 3^(k+1) ≠ 0 := by rw [Nat.pow_succ', Nat.mod_eq_of_lt (by omega)]; decide
  have e2 : 2 % 3^(k+1) ≠ 0 := by rw [Nat.pow_succ', Nat.mod_eq_of_lt (by omega)]; decide
  have a := hp 1 1 e1 e1
  have b := hp 2 2 e2 e2
  rw [Bool.xor_self] at a b
  change false ≠ f 2 at a
  change false ≠ f 4 at b
  have ca : f 2 = true := by cases h : f 2 <;> simp_all
  have cb : f 4 = true := by cases h : f 4 <;> simp_all
  exact hs 2 e2 (ca.trans cb.symm)

theorem label_pairs (k a b : Nat) (ha : a % 3^k ≠ 0) (hb : b % 3^k ≠ 0) :
    hit (label k) a b := pairs id (by simp) k a b ha hb

end Reachable

#print axioms Reachable.two_pairs
#print axioms Reachable.two_prime
#print axioms Reachable.two_square
#print axioms Reachable.one_impossible
#print axioms Reachable.label_pairs
#print axioms Reachable.powers
