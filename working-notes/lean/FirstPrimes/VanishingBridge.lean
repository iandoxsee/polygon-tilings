import FirstPrimes.LeafParity
import FirstPrimes.ThreeVanishing

/-! Link the arithmetic transfers to the two final deductions of §5.
The four-term law and normal form hypotheses remain explicit. -/
namespace FirstPrimes.VanishingBridge
open FirstPrimes.Adjacent FirstPrimes.AuxiliaryThree FirstPrimes.TransferBits
open FirstPrimes.LeafParity
noncomputable section
open Classical

def extendJ (v : ℕ) (ps : List ℕ) (x y : ℤ) : Bit :=
  if Prim v x y then j v ps x y else 0

def addThree (k : ℕ) (ps : List ℕ) := extendJ (3*k) (3::ps)
def compareThree (k : ℕ) (ps : List ℕ) (x y : ℤ) :=
  extendJ (3*k) ps x y + extendJ k ps x y

def boundary (k : ℕ) (ps : List ℕ) (x : ℤ) := w k ps x 1 + w k ps x 3

structure Laws (H : ℤ → ℤ → Bit) : Prop where
  neg : ∀ a b, H (-a) b = H a b
  swap : ∀ a b, H a b = H (2*b) a
  four : ∀ a b, Four H a b

theorem Laws.neg_right {H : ℤ → ℤ → Bit} (h : Laws H) (a b : ℤ) :
    H a (-b) = H a b := by
  rw [h.swap a (-b),mul_neg,h.neg,← h.swap a b]

variable {k : ℕ} {ps : List ℕ}

theorem add_value (l : Level k ps) (no : ¬ 3 ∣ k) (x : ℤ) (hx : x%3 ≠ 0) :
    addThree k ps x 3 = boundary k ps x := by
  have hc : (x : ZMod 3) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
    exact hx
  unfold addThree extendJ boundary
  rw [if_pos (three _ hc),LeafParity.adjoined l no hc]

theorem compare_value (l : Level k ps) (upper : Level (3*k) ps) (div : 3 ∣ k)
    (x : ℤ) (hx : x%3 ≠ 0) :
    compareThree k ps x 1 = boundary (3*k) ps x := by
  have hc : (x : ZMod 3) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
    exact hx
  unfold compareThree extendJ boundary
  rw [if_pos (one _ _),if_pos (one _ _),LeafParity.paired l upper div hc]

/-- The adjoined case after eliminating the exceptional character and
showing boundary vanishing. Only representatives with 3 dividing the
second coordinate need normalization. -/
theorem adjoined (l : Level k ps) (no : ¬ 3 ∣ k)
    (laws : Laws (addThree k ps))
    (normal : ∀ a b : ℤ, Prim (3*k) a b → b%3 = 0 →
      ∃ t : ℤ, t%3 ≠ 0 ∧ addThree k ps a b = addThree k ps t 3)
    (zero : ∀ t : ℤ, t%3 ≠ 0 → boundary k ps t = 0)
    (x y : ℤ) : addThree k ps x y = 0 := by
  have right (a b : ℤ) (hb : b%3 = 0) : addThree k ps a b = 0 := by
    by_cases pr : Prim (3*k) a b
    · obtain ⟨t,ht,e⟩ := normal a b pr hb
      rw [e,add_value l no _ ht,zero _ ht]
    · simp [addThree,extendJ,pr]
  exact ThreeVanishing.adjoined _ laws.neg laws.neg_right laws.four
    (fun a b h => (laws.swap a b).trans (right _ _ h)) right x y

/-- For paired levels, constancy on gcd classes of the weighted arithmetic
sums supplies symmetry. The old consecutive-argument lemma finishes. -/
theorem paired (l : Level k ps) (upper : Level (3*k) ps) (div : 3 ∣ k)
    (laws : Laws (compareThree k ps))
    (per : ∀ t, compareThree k ps (t+↑(3*k:ℕ)) 1 = compareThree k ps t 1)
    (normal : ∀ a b : ℤ, Prim (3*k) a b → a%3 ≠ 0 → b%3 ≠ 0 →
      ∃ t : ℤ, t%3 ≠ 0 ∧ t.natAbs.gcd (3*k) = (a*b).natAbs.gcd (3*k) ∧
        compareThree k ps a b = compareThree k ps t 1)
    (constant : ∀ s t : ℤ, s%3 ≠ 0 → t%3 ≠ 0 →
      s.natAbs.gcd (3*k) = t.natAbs.gcd (3*k) →
      boundary (3*k) ps s = boundary (3*k) ps t)
    (base : boundary (3*k) ps 1 = 0)
    (x y : ℤ) (hx : x%3 ≠ 0) (hy : y%3 ≠ 0) : compareThree k ps x y = 0 := by
  have zero (a b : ℤ) (ha : a%3 ≠ 0) (h : ¬ Prim (3*k) a b) :
      compareThree k ps a b = 0 := by
    have lower : ¬ Prim k a b := by
      intro hh
      apply h
      intro p hp hd h1 h2
      rcases hp.dvd_mul.mp hd with h3|hk
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3
        exact ha (Int.dvd_iff_emod_eq_zero.mp h1)
      · exact hh p hp hk h1 h2
    simp [compareThree,extendJ,h,lower]
  have sym (a b : ℤ) (ha : a%3 ≠ 0) (hb : b%3 ≠ 0) :
      compareThree k ps a b = compareThree k ps b a := by
    by_cases pr : Prim (3*k) a b
    · obtain ⟨s,hs,es,us⟩ := normal a b pr ha hb
      obtain ⟨t,ht,et,ut⟩ := normal b a (fun p hp hd h1 h2 => pr p hp hd h2 h1) hb ha
      rw [us,ut,compare_value l upper div s hs, compare_value l upper div t ht]
      exact constant s t hs ht (by rw [es,et,mul_comm a b])
    · rw [zero a b ha pr,zero b a hb (fun h => pr (fun p hp hd h1 h2 => h p hp hd h2 h1))]
  by_cases hp : Prim (3*k) x y
  case neg => exact zero x y hx hp
  obtain ⟨t,ht,_,et⟩ := normal x y hp hx hy
  obtain ⟨m,hm⟩ := upper.odd
  apply ThreeVanishing.paired _ (↑(3*k:ℕ)) (by omega) (by omega) per
    (fun a => laws.neg a 1) sym laws.swap laws.four _ x y t ht et
  rw [compare_value l upper div 1 (by decide),base]

end
end FirstPrimes.VanishingBridge
