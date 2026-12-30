import TwelveIndices

/-! The remaining eight tests. The arithmetic assertions are hypotheses.
Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted. -/
namespace FirstPrimes.IndexReduction
open FirstPrimes.Lucas

def extra8 : List ℕ := [45,63,75,90,147,150,169,338]
theorem size8 : extra8.length = 8 ∧ extra8.Nodup ∧
    (∀ n ∈ extra8, 30 < n) := by decide

structure Bases8 : Prop extends Bases16 where
  g17 : Good 17
  g19 : Good 19
  g23 : Good 23
  g25 : Good 25
  g27 : Good 27
  g29 : Good 29
  g50 : Good 50
  g54 : Good 54

theorem sixteen_to_eight (h : Bases8) (P : ℕ → Prop)
    (transfer : ∀ m, Good m → P m) :
    (∀ n ∈ extra16, P n) ↔ (∀ n ∈ extra8, P n) := by
  have sub : ∀ n ∈ extra8, n ∈ extra16 := by decide
  have cover : ∀ n ∈ extra16, n ∈ extra8 ∨ n = 50 ∨ n = 54 ∨
      n = 81 ∨ n = 125 ∨ n = 289 ∨ n = 361 ∨ n = 529 ∨ n = 841 := by decide
  refine ⟨fun g n hn => g n (sub n hn),?_⟩
  intro g n hn
  rcases cover n hn with e|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact g n e
  · exact transfer _ h.g50
  · exact transfer _ h.g54
  · exact transfer _ (lift_divisor h.g27 3 (by decide) (by decide) (by decide))
  · exact transfer _ (lift_divisor h.g25 5 (by decide) (by decide) (by decide))
  · exact transfer _ (lift_divisor h.g17 17 (by decide) (by decide) (by decide))
  · exact transfer _ (lift_divisor h.g19 19 (by decide) (by decide) (by decide))
  · exact transfer _ (lift_divisor h.g23 23 (by decide) (by decide) (by decide))
  exact transfer _ (lift_divisor h.g29 29 (by decide) (by decide) (by decide))

theorem universal8 (h : Bases8) :
    Theta ↔ SquarefreeGoal ∧ (∀ n ∈ extra8, Good n) := by
  rw [universal16 h.toBases16,sixteen_to_eight h Good (fun _ g => g)]

theorem remaining8 {P C : ℤ} (a : Admissible P C) (h : Bases8) :
    (∀ n, 30 < n → Witness P C n) ↔
    (∀ n, 30 < n → NoRepeat n → AllSamples P C n) ∧
    (∀ n ∈ extra8, AllSamples P C n) := by
  rw [remaining16 a h.toBases16,
    sixteen_to_eight h (AllSamples P C) (fun _ g => samples_of_good a g)]

theorem next_three (h : Bases8) (g15 : Good 15) (g21 : Good 21) (g26 : Good 26) :
    Theta ↔ SquarefreeGoal ∧ Good 90 ∧ Good 150 ∧ Good 169 := by
  rw [universal8 h]
  refine ⟨fun ⟨sf,g⟩ => ⟨sf,g _ (by decide),g _ (by decide),g _ (by decide)⟩,?_⟩
  rintro ⟨sf,h90,h150,h169⟩
  refine ⟨sf,?_⟩
  have cover : ∀ n ∈ extra8, n=45 ∨ n=63 ∨ n=75 ∨ n=90 ∨ n=147 ∨ n=150 ∨ n=169 ∨ n=338 := by decide
  intro n hn
  rcases cover n hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lift_divisor g15 3 (by decide) (by decide) (by decide)
  · exact lift_divisor g21 3 (by decide) (by decide) (by decide)
  · exact lift_divisor g15 5 (by decide) (by decide) (by decide)
  · exact h90
  · exact lift_divisor g21 7 (by decide) (by decide) (by decide)
  · exact h150
  · exact h169
  exact lift_divisor g26 13 (by decide) (by decide) (by decide)

#print axioms size8
#print axioms sixteen_to_eight
#print axioms universal8
#print axioms remaining8
#print axioms next_three

/-- Conditional on the arithmetic at 26 and 169 in addition to the earlier bases. -/
def extraAfter13 : List ℕ := [45,63,75,90,147,150]

theorem after13 (g26 : Good 26) (g169 : Good 169) (P : ℕ → Prop)
    (transfer : ∀ m, Good m → P m) :
    (∀ n ∈ extra8, P n) ↔ (∀ n ∈ extraAfter13, P n) := by
  have sub : ∀ n ∈ extraAfter13, n ∈ extra8 := by decide
  have cover : ∀ n ∈ extra8, n ∈ extraAfter13 ∨ n = 169 ∨ n = 338 := by decide
  refine ⟨fun g n hn => g n (sub n hn),?_⟩
  intro g n hn
  rcases cover n hn with e|rfl|rfl
  · exact g n e
  · exact transfer _ g169
  exact transfer _ (lift_divisor g26 13 (by decide) (by decide) (by decide))

theorem universalAfter13 (h : Bases8) (g26 : Good 26) (g169 : Good 169) :
    Theta ↔ SquarefreeGoal ∧ (∀ n ∈ extraAfter13, Good n) := by
  rw [universal8 h,after13 g26 g169 Good (fun _ g => g)]

theorem fixedAfter13 {P C : ℤ} (a : Admissible P C)
    (h : Bases8) (g26 : Good 26) (g169 : Good 169) :
    (∀ n, 30 < n → Witness P C n) ↔
    (∀ n, 30 < n → NoRepeat n → AllSamples P C n) ∧
    (∀ n ∈ extraAfter13, AllSamples P C n) := by
  rw [remaining8 a h,after13 g26 g169 (AllSamples P C) (fun _ g => samples_of_good a g)]

#print axioms after13
#print axioms universalAfter13
#print axioms fixedAfter13

def extraAfter21 : List ℕ := [45, 75, 90, 150]

theorem after21 (g21 : Good 21) (P : ℕ → Prop)
    (transfer : ∀ m, Good m → P m) :
    (∀ n ∈ extraAfter13, P n) ↔ (∀ n ∈ extraAfter21, P n) := by
  have sub : ∀ n ∈ extraAfter21, n ∈ extraAfter13 := by decide
  have cover : ∀ n ∈ extraAfter13, n ∈ extraAfter21 ∨ n = 63 ∨ n = 147 := by decide
  refine ⟨fun g n hn => g n (sub n hn),?_⟩
  intro g n hn
  rcases cover n hn with e|rfl|rfl
  · exact g n e
  · exact transfer _ (lift_divisor g21 3 (by decide) (by decide) (by decide))
  exact transfer _ (lift_divisor g21 7 (by decide) (by decide) (by decide))

theorem universalAfter21 (h : Bases8) (g26 : Good 26) (g169 : Good 169) (g21 : Good 21) :
    Theta ↔ SquarefreeGoal ∧ (∀ n ∈ extraAfter21, Good n) := by
  rw [universalAfter13 h g26 g169,after21 g21 Good (fun _ g => g)]

theorem fixedAfter21 {P C : ℤ} (a : Admissible P C)
    (h : Bases8) (g26 : Good 26) (g169 : Good 169) (g21 : Good 21) :
    (∀ n, 30 < n → Witness P C n) ↔
    (∀ n, 30 < n → NoRepeat n → AllSamples P C n) ∧
    (∀ n ∈ extraAfter21, AllSamples P C n) := by
  rw [fixedAfter13 a h g26 g169,after21 g21 (AllSamples P C) (fun _ g => samples_of_good a g)]

#print axioms after21
#print axioms universalAfter21
#print axioms fixedAfter21

/-- The four arithmetic statements are inputs, proved separately in the paper draft. -/
structure FinalBases : Prop extends Bases8 where
  g26 : Good 26
  g169 : Good 169
  g21 : Good 21
  g45 : Good 45
  g75 : Good 75
  g90 : Good 90
  g150 : Good 150

theorem extra_complete (h : FinalBases) : ∀ n ∈ extraAfter21, Good n := by
  have cover : ∀ n ∈ extraAfter21, n = 45 ∨ n = 75 ∨ n = 90 ∨ n = 150 := by decide
  intro n hn
  rcases cover n hn with rfl|rfl|rfl|rfl
  · exact h.g45
  · exact h.g75
  · exact h.g90
  · exact h.g150

theorem universal_squarefree (h : FinalBases) : Theta ↔ SquarefreeGoal := by
  rw [universalAfter21 h.toBases8 h.g26 h.g169 h.g21]
  exact ⟨And.left, fun sf => ⟨sf, extra_complete h⟩⟩

theorem fixed_squarefree {P C : ℤ} (a : Admissible P C) (h : FinalBases) :
    (∀ n, 30 < n → Witness P C n) ↔
    (∀ n, 30 < n → NoRepeat n → AllSamples P C n) := by
  rw [fixedAfter21 a h.toBases8 h.g26 h.g169 h.g21]
  exact ⟨And.left, fun sf => ⟨sf, fun n hn => samples_of_good a (extra_complete h n hn)⟩⟩

#print axioms extra_complete
#print axioms universal_squarefree
#print axioms fixed_squarefree
#print universal_squarefree
#print fixed_squarefree

end FirstPrimes.IndexReduction
