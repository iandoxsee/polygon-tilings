import Bounds42

namespace Granville.Tree42
open Profile41 LayerPrimitive Real

def charge (ps : List ℕ) (sharp : Bool) : ℕ :=
  if sharp then
    if ps.headD 0=2 then max 7 ((lg ((ps.drop 1).headD 0)+3)/4) else lg (ps.headD 0)
  else lg ps.prod

/-- Necessary inequalities at a comparison point, after replacing the
    inherited loss by an upper bound and the totient by a lower bound.
    u is the actual cofactor divided by the one at the comparison point.
    In a terminal comparison u = 1. -/
def Debt (c sharp : Bool) (pre rest : List ℕ) (h u : ℝ) : Prop :=
  let ps := pre ++ rest
  let n : ℝ := ps.prod
  let W : ℝ := 2^(ps.length-1)
  let t : ℝ := charge ps sharp
  1 ≤ u ∧ (sharp = true → u = 1) ∧
  ∀ j ≤ pre.length,
    let a := pre.take j
    let s := pre.drop j ++ rest
    let m := a.prod
    let k : ℝ := s.prod
    let f : ℝ := ph a
    30 ≤ k → 3 ≤ n ∧
    if c then
      h*((u*ph s)*f-f*(0.6761*(k*u)+10.15)) ≤
      10.15*f*(5.5+log ((m/m.gcd 30 : ℕ) : ℝ))+
       (if sharp then W*t/10+log n else (W+1)*log (n*u))
    else
      h*(0.119*(k*u)-(delta m:ℝ)/1000-u*inherited s/2-11/(k*u)) ≤
      log ((m/m.gcd 6 : ℕ) : ℝ)+8+log 2/2*s.length

lemma log_nat_nonneg (d : ℕ) : 0 ≤ log (d:ℝ) := by
  by_cases hd : d = 0
  · simp [hd]
  apply log_nonneg
  exact_mod_cast (show 1 ≤ d by omega)

theorem no_debt {c sharp : Bool} {pre rest : List ℕ} {h u : ℝ} {H : ℕ}
    (bad : Debt c sharp pre rest h u) (hh : ↑H/3 ≤ h)
    (ok : passes pre rest H sharp = true) : False := by
  let ps := pre ++ rest
  let W := 2^(ps.length-1)
  let t := charge ps sharp
  have witness : ∃ j ≤ pre.length,
      test c H ps.prod W t (pre.take j) (pre.drop j ++ rest) = true := by
    have ok' : (List.range (pre.length+1)).any (fun j =>
        test c H ps.prod W t (pre.take j) (pre.drop j ++ rest)) = true := by
      cases c
      · exact (Bool.and_eq_true _ _ |>.mp ok).1
      · exact (Bool.and_eq_true _ _ |>.mp ok).2
    simpa [List.any_eq_true,Nat.lt_succ_iff] using ok'
  obtain ⟨j,hj,y⟩ := witness
  obtain ⟨hu,hs,ineq⟩ := bad
  specialize ineq j hj
  dsimp only at ineq
  have hh' : 0 ≤ h := le_trans (by positivity) hh
  cases c with
  | false =>
    obtain ⟨k,z⟩ := d6 y hh
    have co := log_nat_nonneg ((pre.take j).prod / (pre.take j).prod.gcd 6)
    simp only [Bool.false_eq_true,ite_false] at ineq
    exact (ineq k).2.not_gt (grow_d6 (by linarith) hh' hu (by positivity) (by positivity)
      le_rfl z)
  | true =>
    let a := pre.take j
    let s := pre.drop j ++ rest
    let n := ps.prod
    have co := log_nat_nonneg (a.prod / a.prod.gcd 30)
    obtain ⟨k,z⟩ := c30 y hh (le_refl ((W:ℝ)*t/10))
    obtain ⟨hn,ineq⟩ := ineq k
    simp only [ite_true] at ineq
    simp only [W, Nat.cast_pow, Nat.cast_ofNat] at z
    cases sharp with
    | true =>
      simp only [hs rfl,ite_true,mul_one,one_mul] at ineq
      rw [add_assoc] at z
      exact ineq.not_gt z
    | false =>
      have base : 10.15*(ph a:ℝ)*(5.5+log ((a.prod/a.prod.gcd 30 : ℕ) : ℝ))+
          ((2:ℝ)^(ps.length-1)+1)*log n <
          h*((ph s:ℝ)*ph a-(ph a:ℝ)*(0.6761*(s.prod:ℝ)+10.15)) := by
        change _ + (2:ℝ)^(ps.length-1)*(lg n:ℝ)/10+log n < _ at z
        linarith! only [z, mul_le_mul_of_nonneg_left (lg_bound n)
          (show 0 ≤ (2:ℝ)^(ps.length-1) by positivity)]
      exact ineq.not_gt (grow_c30 hn (by positivity) hh' hu (by positivity)
        (by positivity) le_rfl base)

def ManyDebt (h : ℝ) : Prop :=
  ∃ k S C M j E : ℝ, 10000 ≤ k ∧ S ≤ 0.16 ∧ (1-S)*k ≤ C ∧
    M ≤ 3*log k ∧ j ≤ log k ∧ E ≤ 8*log k ∧
    (h*(0.119*k-1.5-S*k/2-11/k) ≤ 8+M+0.35*j ∨
     h*(C-0.6761*k-10.15) ≤ 10.15*(5.5+M)+E)

def Cone (ps : List ℕ) : Prop :=
  ∃ pre qs a, ps = pre ++ qs ∧ List.Forall₂ (· ≤ ·) (floorList a qs.length) qs ∧
    passes pre (floorList a qs.length) 1 false = true

def Comparisons (ps : List ℕ) (h : ℝ) : Prop :=
  1/3 ≤ h ∧
  (10 ≤ ps.length → ManyDebt h) ∧
  (ps.length < 10 →
    (∃ c, Debt c true ps [] h 1) ∧
    ∀ pre qs a, ps = pre ++ qs →
      List.Forall₂ (· ≤ ·) (floorList a qs.length) qs →
      ∃ c u, Debt c false pre (floorList a qs.length) h u)

/-- The first two premises concern only the earlier bases and named pairs.
    The height and analytical consequences of failure and the low-height
    exclusions must still be supplied by the caller. -/
theorem conditional42 (height : ℤ → ℤ → ℝ)
    (old : ∀ n, (MinimalIndex n ∧ n ≤ 1000) ∨ n ∈ extra → Good n)
    (pairs : ∀ m ∈ oddBases, Good m ∧ Good (2*m))
    (paper : ∀ n, 1000 < n → Squarefree n → n ∉ lastTwenty →
      ∀ P Q, Admissible P Q → ¬HasWitness P Q n →
        Comparisons n.primeFactorsList (height P Q))
    (low : ∀ n, 1000 < n → Squarefree n → n ∉ lastTwenty →
      n.primeFactorsList.length < 10 → ¬Cone n.primeFactorsList →
      passes n.primeFactorsList [] 12 true = true →
      ∀ P Q, Admissible P Q → ¬HasWitness P Q n → 1/3 ≤ height P Q →
        ∃ H : ℕ, ↑H/3 ≤ height P Q ∧ passes n.primeFactorsList [] H true = true) :
    ∀ n : ℕ, 30 < n → Good n := by
  intro n hn P Q hp
  by_contra fail
  obtain ⟨A,B,l,hab,small,_,_,no⟩ := descendFailure hp hn fail
  by_cases e : l ≤ 1000
  · exact no (old _ (.inl ⟨small,e⟩) _ _ hab)
  have sf : Squarefree l := by
    rcases minimal_shape small with h|h
    · exact h
    · simp [repeatedBases] at h
      omega
  have hl := Nat.lt_of_not_ge e
  by_cases r : l ∈ lastTwenty
  · apply no
    rcases inventory _ r with h|h|h
    · exact old _ (.inr h) _ _ hab
    · exact (pairs _ h).1 _ _ hab
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
      exact (pairs _ hm).2 _ _ hab
  obtain ⟨hh,many,short⟩ := paper _ hl sf r A B hab no
  by_cases big : 10 ≤ l.primeFactorsList.length
  · obtain ⟨k,S,C,M,j,E,hk,hs,hc,hm,hj,he,bad⟩ := many big
    have z := large_cut hk hs hc hm hj he hh
    exact bad.elim z.1.not_ge z.2.not_ge
  have size := Nat.lt_of_not_ge big
  obtain ⟨⟨c,endpt⟩,grow⟩ := short size
  have outside : ¬Cone l.primeFactorsList := by
    rintro ⟨pre,qs,a,eq,le,ok⟩
    obtain ⟨c,u,bad⟩ := grow pre qs a eq le
    exact no_debt bad (by simpa using hh) ok
  rcases alternatives hl sf with h|h|h|h
  · contradiction
  · contradiction
  · obtain ⟨H,ok,y⟩ := low _ hl sf r size outside h A B hab no hh
    exact no_debt endpt ok y
  · exact outside h

#print axioms no_debt
#print axioms conditional42
end Granville.Tree42
