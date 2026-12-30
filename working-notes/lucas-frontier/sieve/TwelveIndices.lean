import EightIndices

/-! Conditional reduction after 11, 22, 49 and 98. The base arithmetic
statements remain hypotheses. Crucially, 22 also supplies 44.
Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted. -/
namespace FirstPrimes.IndexReduction
open FirstPrimes.Lucas

def Theta := ∀ n : ℕ, 30 < n → Good n
def SquarefreeGoal := ∀ n : ℕ, 30 < n → NoRepeat n → Good n

def extra16 : List ℕ :=
  [45,50,54,63,75,81,90,125,147,150,169,289,338,361,529,841]

def small10 : List ℕ := [45,50,54,63,75,81,90,125,147,150]
def large6 : List ℕ := [169,289,338,361,529,841]

theorem size16 : extra16.length = 16 ∧ extra16.Nodup ∧
    (∀ n ∈ extra16, 30 < n) ∧ extra16 = small10 ++ large6 ∧
    small10.length = 10 ∧ large6.length = 6 := by decide

/-- On the residual list the first ten have only the primes 2,3,5,7.
Each of the last six has a prime outside that set. -/
theorem support_split {n : ℕ} (h : n ∈ extra16) :
    (n ∈ small10 ↔ Supported n 210) ∧ (n ∈ large6 ↔ ¬ Supported n 210) := by
  have low : ∀ m ∈ small10, m ∣ 210^4 := by decide
  have high : ∀ m ∈ large6, ∃ p ∈ [13,17,19,23,29], Nat.Prime p ∧ p ∣ m ∧ ¬ p ∣ 210 := by
    decide
  have a : n ∈ small10 → Supported n 210 :=
    fun hn p hp hd => hp.dvd_of_dvd_pow (hd.trans (low n hn))
  have b : n ∈ large6 → ¬ Supported n 210 := by
    intro hn hs
    obtain ⟨p,_,hp,hd,off⟩ := high n hn
    exact off (hs p hp hd)
  rw [size16.2.2.2.1,List.mem_append] at h
  exact ⟨⟨a,fun hs => h.resolve_right (fun m => b m hs)⟩,
    ⟨b,fun hs => h.resolve_left (fun m => hs (a m))⟩⟩

theorem lift_supported {m r : ℕ} (g : Good m) (hm : 1 < m)
    (hr : 0 < r) (s : Supported r m) : Good (r*m) := by
  intro P C h
  exact (samples_iff hm).mp (samples_of_good h g) r hr s

theorem lift_divisor {m : ℕ} (g : Good m) (r : ℕ) (hm : 1 < m)
    (hr : 0 < r) (d : r ∣ m) : Good (r*m) :=
  lift_supported g hm hr (fun _ _ hd => hd.trans d)

theorem bridge121 (g : Good 11) : Good 121 :=
  lift_divisor g 11 (by decide) (by decide) (by decide)
theorem bridge242 (g : Good 22) : Good 242 :=
  lift_divisor g 11 (by decide) (by decide) (by decide)
theorem bridge44 (g : Good 22) : Good 44 :=
  lift_divisor g 2 (by decide) (by decide) (by decide)

/-- Eleven inputs suffice for these twelve positions. -/
structure Bases16 : Prop where
  g11 : Good 11
  g22 : Good 22
  g28 : Good 28
  g32 : Good 32
  g36 : Good 36
  g40 : Good 40
  g48 : Good 48
  g49 : Good 49
  g52 : Good 52
  g60 : Good 60
  g98 : Good 98

theorem twenty_to_sixteen (h : Bases16) (P : ℕ → Prop)
    (transfer : ∀ m, Good m → P m) :
    (∀ n ∈ extra20, P n) ↔ (∀ n ∈ extra16, P n) := by
  have sub : ∀ n ∈ extra16, n ∈ extra20 := by decide
  have cover : ∀ n ∈ extra20,
      n=49 ∨ n=98 ∨ n=121 ∨ n=242 ∨ n ∈ extra16 := by decide
  refine ⟨fun g n hn => g n (sub n hn),?_⟩
  intro g n hn
  rcases cover n hn with rfl|rfl|rfl|rfl|mem
  · exact transfer _ h.g49
  · exact transfer _ h.g98
  · exact transfer _ (bridge121 h.g11)
  · exact transfer _ (bridge242 h.g22)
  exact g _ mem

/-- Fixed-sequence version. Each residual test includes all supported samples. -/
theorem remaining16 {P C : ℤ} (a : Admissible P C) (h : Bases16) :
    (∀ n, 30 < n → Witness P C n) ↔
    (∀ n, 30 < n → NoRepeat n → AllSamples P C n) ∧
    (∀ n ∈ extra16, AllSamples P C n) := by
  rw [remaining20 a h.g28 h.g32 h.g36 h.g40 (bridge44 h.g22) h.g48 h.g52 h.g60,
    twenty_to_sixteen h (AllSamples P C) (fun _ g => samples_of_good a g)]

/-- Universal version. Good quantifies over all admissible coefficient pairs. -/
theorem universal16 (h : Bases16) :
    Theta ↔ SquarefreeGoal ∧ (∀ n ∈ extra16, Good n) := by
  unfold Theta SquarefreeGoal
  rw [universal20 h.g28 h.g32 h.g36 h.g40 (bridge44 h.g22) h.g48 h.g52 h.g60,
    twenty_to_sixteen h Good (fun _ g => g)]

theorem ten_and_six (h : Bases16) :
    Theta ↔ SquarefreeGoal ∧ (∀ n ∈ small10, Good n) ∧ (∀ n ∈ large6, Good n) := by
  rw [universal16 h,size16.2.2.2.1]
  simp only [List.mem_append]
  constructor
  · exact fun ⟨sf,g⟩ => ⟨sf,fun n hn => g n (.inl hn),fun n hn => g n (.inr hn)⟩
  exact fun ⟨sf,a,b⟩ => ⟨sf,fun n hn => hn.elim (a n) (b n)⟩

/-- Possible future targets. Nothing here asserts they all hold. -/
def roadmap : List ℕ := [15,17,19,21,23,25,26,27,29]
def last5 : List ℕ := [50,54,90,150,169]

set_option maxHeartbeats 1000000 in
theorem roadmap_cover : ∀ n ∈ extra16, n ∈ last5 ∨
    ∃ m ∈ roadmap, ∃ r ∈ [3,5,7,13,17,19,23,29], 1 < m ∧ 0 < r ∧ r ∣ m ∧ n=r*m := by
  decide

/-- Proving nine additional low bases would remove eleven residual tests. -/
theorem conditional_five (h : Bases16) (future : ∀ m ∈ roadmap, Good m) :
    Theta ↔ SquarefreeGoal ∧ (∀ n ∈ last5, Good n) := by
  rw [universal16 h]
  have sub : ∀ n ∈ last5, n ∈ extra16 := by decide
  refine ⟨fun ⟨sf,g⟩ => ⟨sf,fun n hn => g _ (sub n hn)⟩,?_⟩
  rintro ⟨sf,g⟩
  refine ⟨sf,?_⟩
  intro n hn
  rcases roadmap_cover n hn with e|⟨m,hm,r,_,pos,pr,d,rfl⟩
  · exact g _ e
  exact lift_divisor (future m hm) r pos pr d

#print axioms size16
#print axioms support_split
#print axioms lift_supported
#print axioms bridge44
#print axioms bridge121
#print axioms bridge242
#print axioms remaining16
#print axioms universal16
#print axioms ten_and_six
#print axioms roadmap_cover
#print axioms conditional_five
end FirstPrimes.IndexReduction
