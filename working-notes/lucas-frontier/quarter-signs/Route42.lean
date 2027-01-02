import Tree42

namespace Granville.Tree42
open Profile41 LayerPrimitive

lemma step {a p : ℕ} (hp : Nat.Prime p) (h : wheel a < p) : wheel (a+1) ≤ p := by
  have h2 : p%2=0 → p=2 := fun e =>
    (((Nat.prime_def.mp hp).2 2 (Nat.dvd_of_mod_eq_zero e)).resolve_left (by decide)).symm
  have h3 : p%3=0 → p=3 := fun e =>
    (((Nat.prime_def.mp hp).2 3 (Nat.dvd_of_mod_eq_zero e)).resolve_left (by decide)).symm
  unfold wheel at *
  split_ifs at * <;> omega

def Above (a : ℕ) (qs : List ℕ) : Prop :=
  qs.Pairwise (· < ·) ∧ ∀ p ∈ qs, Nat.Prime p ∧ wheel a ≤ p

lemma advance {a p : ℕ} {qs : List ℕ} (h : Above a (p::qs)) : Above (a+1) qs := by
  obtain ⟨⟨h1,h2⟩,⟨_,h3⟩,h4⟩ := show
      ((∀ v ∈ qs, p < v) ∧ qs.Pairwise (· < ·)) ∧
      (Nat.Prime p ∧ wheel a ≤ p) ∧ ∀ v ∈ qs, Nat.Prime v ∧ wheel a ≤ v by
    simpa [Above] using h
  exact ⟨h2,fun v hv => ⟨(h4 v hv).1, step (h4 v hv).1 (h3.trans_lt (h1 v hv))⟩⟩

lemma floor_le {a : ℕ} {qs : List ℕ} (h : Above a qs) :
    List.Forall₂ (· ≤ ·) (floorList a qs.length) qs := by
  induction qs generalizing a with
  | nil => exact .nil
  | cons p ps ih => exact .cons (h.2 p (by simp)).2 (ih (advance h))

def Covered (ps : List ℕ) : Prop :=
  leaf ps = true ∨ ∃ pre qs a, ps = pre ++ qs ∧
    List.Forall₂ (· ≤ ·) (floorList a qs.length) qs ∧
    passes pre (floorList a qs.length) 1 false = true

lemma sound {u a : ℕ} {pre qs : List ℕ} (h : Above a qs)
    (done : scan u qs.length a pre = true) : Covered (pre ++ qs) := by
  induction u generalizing a pre qs with
  | zero => simp [scan] at done
  | succ u ih =>
    cases qs with
    | nil => left; simpa [scan] using done
    | cons p qs =>
      simp only [List.length_cons,scan,Bool.or_eq_true,Bool.and_eq_true] at done
      rcases done with pass|⟨take,skip⟩
      · exact .inr ⟨pre,p::qs,a,rfl,floor_le h,pass⟩
      rcases (h.2 p (by simp)).2.eq_or_lt with he|hl
      · subst p
        simpa using ih (advance h) take
      · apply ih (a := a+1) (qs := p::qs) (pre := pre) _ skip
        refine ⟨h.1, fun v hv => ⟨(h.2 v hv).1, step (h.2 v hv).1 ?_⟩⟩
        rcases List.mem_cons.mp hv with rfl|hv
        · exact hl
        · exact hl.trans ((List.pairwise_cons.mp h.1).1 v hv)

lemma sorted_factors {n : ℕ} (hn : n ≠ 0) (sf : Squarefree n) :
    Above 0 n.primeFactorsList := by
  refine ⟨?_,fun p hp => ⟨Nat.prime_of_mem_primeFactorsList hp,
    (Nat.prime_of_mem_primeFactorsList hp).two_le⟩⟩
  have s := (Nat.primeFactorsList_sorted n).pairwise
  have d := (Nat.squarefree_iff_nodup_primeFactorsList hn).mp sf
  generalize n.primeFactorsList = ps at *
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.pairwise_cons] at s ⊢
    rw [List.nodup_cons] at d
    exact ⟨fun v hv => (s.1 v hv).lt_of_ne (by rintro rfl; exact d.1 hv),ih s.2 d.2⟩

def extra : List ℕ := [1110,1190,1230,1290,1330,1410,1430,1610]

theorem inventory (n : ℕ) (h : n ∈ lastTwenty) :
    n ∈ extra ∨ n ∈ oddBases ∨ n ∈ oddBases.map (2*·) := by
  simp only [lastTwenty, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n <;> decide

/-- This statement involves no assumptions about the height estimates. -/
theorem alternatives {n : ℕ} (hn : 1000 < n) (sf : Squarefree n) :
    let ps := n.primeFactorsList
    10 ≤ ps.length ∨ n ∈ lastTwenty ∨ passes ps [] 12 true = true ∨
    ∃ pre qs a, ps = pre ++ qs ∧ List.Forall₂ (· ≤ ·) (floorList a qs.length) qs ∧
       passes pre (floorList a qs.length) 1 false = true := by
  dsimp only
  by_cases big : 10 ≤ n.primeFactorsList.length
  · exact Or.inl big
  right
  have nz : n ≠ 0 := by omega
  have table := rows ⟨n.primeFactorsList.length,by omega⟩
  rcases sound (sorted_factors nz sf) table with h|h
  · simp only [List.nil_append,leaf,Nat.prod_primeFactorsList nz,Bool.or_eq_true,
      decide_eq_true_eq,beq_iff_eq,List.contains_iff_mem] at h
    rcases h with ((h|h)|h)|h
    · omega
    · subst n
      exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp sf 5 (by decide)) (by decide))
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- Separate paper inputs by the exact tests needed. -/
theorem assemble42
    (old : ∀ n, (MinimalIndex n ∧ n ≤ 1000) ∨ n ∈ extra → Good n)
    (pairs : ∀ m ∈ oddBases, Good m ∧ Good (2*m))
    (many : ∀ n, 1000 < n → Squarefree n → 10 ≤ n.primeFactorsList.length → Good n)
    (cones : ∀ n, 1000 < n → Squarefree n → ∀ pre qs a,
        n.primeFactorsList = pre ++ qs →
        List.Forall₂ (· ≤ ·) (floorList a qs.length) qs →
        passes pre (floorList a qs.length) 1 false = true → Good n)
    (ends : ∀ n, 1000 < n → Squarefree n → n ∉ lastTwenty →
        passes n.primeFactorsList [] 12 true = true → Good n) :
    ∀ n : ℕ, 30 < n → Good n := by
  intro n hn P Q hp
  by_contra bad
  obtain ⟨a,b,l,hab,small,_,_,no⟩ := descendFailure hp hn bad
  apply no
  suffices g : Good l from g a b hab
  by_cases e : l ≤ 1000
  · exact old _ (.inl ⟨small,e⟩)
  have sf : Squarefree l := by
    rcases minimal_shape small with h|h
    · exact h
    · simp [repeatedBases] at h
      omega
  have hl := Nat.lt_of_not_ge e
  by_cases r : l ∈ lastTwenty
  · rcases inventory _ r with h|h|h
    · exact old _ (.inr h)
    · exact (pairs _ h).1
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
      exact (pairs _ hm).2
  rcases alternatives hl sf with h|h|h|⟨p,q,i,eq,lo,test⟩
  · exact many _ hl sf h
  · contradiction
  · exact ends _ hl sf r h
  · exact cones _ hl sf p q i eq lo test

#print axioms alternatives
#print axioms assemble42
end Granville.Tree42
