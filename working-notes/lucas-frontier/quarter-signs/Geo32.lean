import PackingGeo31

/-!
Two active multipliers and their companions. The two comparisons leave
one unpaired sign at an interior label. The analytic construction that
supplies such a comparison is in geometry32.md.
-/
namespace Granville.Geometry32
open Finset Geometry31

variable {A E T : Finset ℕ} {D n a b r s : ℕ} {allowed : ℕ → ℕ → Prop}

def block (A : Finset ℕ) (n a b r : ℕ) :=
  A.filter fun i => a ≤ i ∧ i < b ∧ n < r*i % (2*n)

/-- Sign changes once, at a real threshold between integer labels. -/
def Cross (n a b j r : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → (n < r*i % (2*n) ↔ i < j)

lemma noBlock (h : PositiveBlock n (b-a) a s) :
    block A n a b s = ∅ := by
  ext i
  simp only [block, mem_filter, notMem_empty, iff_false]
  exact fun ⟨_,l,u,t⟩ => lt_asymm t (noNegative h l (by omega))

lemma splitParity {j r' : ℕ} (hj : j ∈ A) (lo : a ≤ j) (hi : j < b)
    (h : Cross n a b j r) (h' : Cross n a b (j+1) r') :
    (block A n a b r').card % 2 ≠ (block A n a b r).card % 2 := by
  have z : block A n a b r' = insert j (block A n a b r) := by
    ext i
    simp only [block,mem_filter,mem_insert]
    constructor
    · rintro ⟨ha,l,u,x⟩
      have := (h' i l u).mp x
      by_cases e : i=j
      · exact Or.inl e
      exact Or.inr ⟨ha,l,u,(h i l u).mpr (by omega)⟩
    · rintro (rfl|⟨ha,l,u,x⟩)
      · exact ⟨hj,lo,hi,(h' _ lo hi).mpr (by omega)⟩
      exact ⟨ha,l,u,(h' i l u).mpr (Nat.lt_succ_of_lt ((h i l u).mp x))⟩
  have out : j ∉ block A n a b r := by
    simp only [block,mem_filter]
    exact fun ⟨_,l,u,t⟩ => (lt_irrefl j) ((h j l u).mp t)
  rw [z,card_insert_of_notMem out]
  omega

/-- At each distance the construction either singles out the first
label directly or brackets one arbitrary interior label. -/
def Supply (allowed : ℕ → ℕ → Prop) (A : Finset ℕ) (n a b : ℕ) :=
  (∃ r s, allowed r s ∧ PositiveBlock n (b-a) a s ∧ Separates n (b-a) a r) ∨
  (∃ j ∈ A, a ≤ j ∧ j < b ∧
     (∃ r s, allowed r s ∧ PositiveBlock n (b-a) a s ∧ Cross n a b j r) ∧
     (∃ r s, allowed r s ∧ PositiveBlock n (b-a) a s ∧ Cross n a b (j+1) r))

lemma conflict (ha : a ∈ A) (lt : a < b) (h : Supply allowed A n a b)
    (same : ∀ r s, allowed r s →
      (block A n a b r).card % 2 = (block A n a b s).card % 2) : False := by
  have zero {r s} (ok : allowed r s) (pos : PositiveBlock n (b-a) a s) :
      (block A n a b r).card % 2 = 0 := by
    rw [same r s ok,noBlock pos]
    rfl
  rcases h with ⟨r,s,ok,p,w⟩|⟨j,hj,l,u,⟨r,s,ok,p,w⟩,⟨r',s',ok',p',w'⟩⟩
  · have := gap ha lt w (zero ok p)
    omega
  exact splitParity hj l u w w' ((zero ok' p').trans (zero ok p).symm)

theorem bound (dp : 0 < D) (sub : T ⊆ A) (cap : ∀ a ∈ T, a ≤ n)
    (supply : ∀ a ∈ T, a ∉ E → ∀ b ∈ T, a < b → b-a ≤ D → Supply allowed A n a b)
    (same : ∀ a ∈ T, ∀ b ∈ T, a < b → ∀ r s, allowed r s →
      (block A n a b r).card % 2 = (block A n a b s).card % 2) :
    T.card ≤ E.card + (n/D+1) := by
  have spaced (a : ℕ) (ha : a ∈ T \ E) (b : ℕ) (hb : b ∈ T \ E) (lt : a < b) :
      a / D < b / D := by
    obtain ⟨ha,ne⟩ := mem_sdiff.mp ha
    have hb := (mem_sdiff.mp hb).1
    have g : D < b-a := by
      by_contra! bd
      exact conflict (sub ha) lt (supply a ha ne b hb lt bd) (same a ha b hb lt)
    apply (Nat.le_div_iff_mul_le dp).mpr
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self a D) D).trans (by omega)
  have le : (T \ E).card ≤ n/D+1 := by
    rw [← card_range (n/D+1)]
    apply card_le_card_of_injOn (fun a => a/D)
    · intro a ha
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (cap a (mem_sdiff.mp ha).1)))
    · intro a ha b hb eq
      rcases lt_trichotomy a b with l|h|l
      · exact False.elim ((spaced a ha b hb l).ne eq)
      · exact h
      exact False.elim ((spaced b hb a ha l).ne eq.symm)
  have u := card_le_card (show T ⊆ (T \ E) ∪ E by
    intro a h
    by_cases h' : a ∈ E
    · exact mem_union_right _ h'
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,h'⟩))
  have v := card_union_le (T \ E) E
  omega

#print axioms splitParity
#print axioms conflict
#print axioms bound
end Granville.Geometry32
