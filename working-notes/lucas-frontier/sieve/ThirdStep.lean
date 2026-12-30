import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ian Doxsee used Astra 6.3 extensively. A single step of the two-threshold induction. -/
namespace FirstPrimes.ThirdStep
open Finset

lemma active {q m w i : ℕ} (hm : 4≤m) (hw : q+1=3*m*w)
    (odd : i%2=1) (lt : i<2*m) :
    q*i/(2*m)%3≠1 ↔ w%2=0 ∨ m<i := by
  have e : q*i+i=3*m*(w*i) := by rw [←mul_assoc,←hw,add_mul,one_mul]
  have a : w*i%2=w%2 := by rw [Nat.mul_mod,odd,mul_one,Nat.mod_mod]
  by_cases h : w%2=0
  · have p : 0<w*i := by by_contra! ne; rw [show w*i=0 by omega,mul_zero] at e; omega
    obtain ⟨k,hk⟩ : ∃ k, w*i=2*k+2 := ⟨w*i/2-1,by omega⟩
    rw [hk] at e
    have t : q*i/(2*m)=3*k+2 := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    omega
  · obtain ⟨k,hk⟩ : ∃ k, w*i=2*k+1 := ⟨w*i/2,by omega⟩
    rw [hk] at e
    by_cases z : i≤m
    · have t : q*i/(2*m)=3*k+1 := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
      omega
    · have t : q*i/(2*m)=3*k := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
      omega

lemma paired (s : Finset ℕ) (a : ℕ) (ha : a%4=0)
    (h : ∀ i∈s, i%2=1 ∧ i≤a ∧ a-i∈s) : s.card%2=0 := by
  let L := s.filter (fun i => 2*i<a)
  let R := s.filter (fun i => a<2*i)
  have e : s=L∪R := by
    ext i
    simp only [L,R,mem_union,mem_filter]
    by_cases v : i∈s
    · have := (h i v).1
      exact iff_of_true v (by simp [v]; omega)
    · simp [v]
  have d : Disjoint L R := by
    rw [disjoint_left]
    intro i hi hr
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hr).2
    omega
  have eq : L.card=R.card := by
    apply card_bij (fun i _ => a-i)
    · intro i hi
      obtain ⟨x,y⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(h i x).2.2,by omega⟩
    · intro i hi j hj e
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      omega
    · intro i hi
      obtain ⟨x,y⟩ := mem_filter.mp hi
      have := (h i x).2.1
      exact ⟨a-i,mem_filter.mpr ⟨(h i x).2.2,by omega⟩,by omega⟩
  rw [e,card_union_of_disjoint d,eq]
  omega

def allActive (q m : ℕ) :=
  (range (2*m)).filter (fun i => i%2=1 ∧ q*i/(2*m)%3≠1)

def seen (q m T : ℕ) := (allActive q m).filter (fun i => q*i<2*m*T)
def triples (q m T : ℕ) := (range (2*m)).filter
  (fun i => i%2=1 ∧ 3*i<2*m ∧ q*(3*i)/(2*m)%3≠1 ∧ q*(3*i)<2*m*T)

lemma criterion {q m w : ℕ} (hm : 4≤m) (hw : q+1=3*m*w) (i : ℕ) :
    i∈allActive q m ↔ i<2*m ∧ i%2=1 ∧ (w%2=0 ∨ m<i) := by
  simp only [allActive,mem_filter,mem_range]
  by_cases a : i%2=1
  · by_cases b : i<2*m
    · rw [active hm hw a b]
    · simp [b]
  · simp [a]

lemma all_even {q m w : ℕ} (hm : 4≤m) (four : m%4=0) (hw : q+1=3*m*w) :
    (allActive q m).card%2=0 := by
  by_cases a : w%2=0
  · apply paired _ (2*m) (by omega)
    intro i hi
    rw [criterion hm hw] at hi ⊢
    omega
  · apply paired _ (3*m) (by omega)
    intro i hi
    rw [criterion hm hw] at hi ⊢
    omega

lemma next_cut {q m w T : ℕ} (hm : 4≤m) (four : m%4=0) (hw : q+1=3*m*w)
    (lo : m*q < m*T+q) (check : (seen q m T).card%2=0) :
    2*m*q < 2*m*T+q := by
  have h := all_even hm four hw
  have t : 2*m-1 ∈ allActive q m := (criterion hm hw _).mpr (by omega)
  by_contra! k
  have e : seen q m T=(allActive q m).erase (2*m-1) := by
    ext i
    simp only [seen,mem_filter,mem_erase]
    constructor
    · rintro ⟨hi,lt⟩
      refine ⟨?_,hi⟩
      intro eq
      have ht : i+1=2*m := by omega
      nlinarith
    · rintro ⟨ne,hi⟩
      have b := (criterion hm hw i).mp hi
      have ht : i+2≤2*m := by omega
      exact ⟨hi,by nlinarith⟩
  rw [e,card_erase_of_mem t] at check
  have := card_pos.mpr ⟨_,t⟩
  omega

theorem step {q m w T : ℕ} (hm : 4≤m) (four : m%4=0) (hw : q+1=3*m*w)
    (lo : m*q < m*T+q) (check : (seen q m T).card%2=0)
    (second : (triples q m T).card%2=1) :
    2*m*q < 2*m*T+q ∧ w%2=0 := by
  have better := next_cut hm four hw lo check
  refine ⟨better,?_⟩
  by_contra a
  have crit (i : ℕ) : i ∈ triples q m T ↔ i%2=1 ∧ m<3*i ∧ 3*i<2*m := by
    simp only [triples,mem_filter,mem_range]
    by_cases o : i%2=1
    · by_cases h : 3*i<2*m
      · rw [active hm hw (by omega) h]
        have : q*(3*i)<2*m*T := by nlinarith [Nat.mul_le_mul_left q (show 3*i+1≤2*m by omega)]
        omega
      · omega
    · omega
  have x : (triples q m T).card%2=0 := by
    apply paired _ m four
    intro i hi
    rw [crit] at hi ⊢
    omega
  omega

/-- If both parity equations hold at every admissible dyadic scale,
the positive integer q+1 is divisible by unbounded powers of two. -/
theorem no_survivor {q T : ℕ} (base : 12 ∣ q+1) (start : 4*q<4*T+q)
    (tests : ∀ k : ℕ, let m := 4*2^k
      3*m ∣ q+1 → (seen q m T).card%2=0 ∧ (triples q m T).card%2=1) :
    False := by
  have chain (k : ℕ) :
      3*(4*2^k)∣q+1 ∧ (4*2^k)*q<(4*2^k)*T+q := by
    induction k with
    | zero => simpa using And.intro base start
    | succ k ih =>
      have z := tests k ih.1
      obtain ⟨w,hw⟩ := ih.1
      have p : 0<2^k := Nat.two_pow_pos k
      have a := step (m:=4*2^k) (by omega) (by omega) hw ih.2 z.1 z.2
      rw [show 4*2^(k+1)=2*(4*2^k) by rw [pow_succ]; ring]
      refine ⟨⟨w/2,?_⟩,a.1⟩
      have e : 2*(w/2)=w := by omega
      rw [hw,show 3*(2*(4*2^k))*(w/2)=3*(4*2^k)*(2*(w/2)) by ring,e]
  have h := Nat.le_of_dvd (show 0<q+1 by omega) (chain (q+1)).1
  have p := Nat.lt_two_pow_self (n:=q+1)
  omega


/-- Odd upper list. At scales 6m | q+1 the relevant residue is 2 or 5 modulo six. -/
def upperActive (q m i : ℕ) : Prop :=
    q*i/(2*m)%6=0 ∨ q*i/(2*m)%6=5

instance (q m i : ℕ) : Decidable (upperActive q m i) := by unfold upperActive; infer_instance

lemma upper_floor {q m w i : ℕ} (hw : q+1=6*m*w)
    (odd : i%2=1) (lt : i<2*m) : q*i/(2*m)+1=3*w*i := by
  have h : q*i+i=6*m*w*i := by rw [←hw,add_mul,one_mul]
  have pos : 0<3*w*i := by
    by_contra! ne
    have e : 6*m*w*i = 2*m*(3*w*i) := by ring
    rw [e, show 3*w*i=0 by omega,mul_zero] at h
    omega
  obtain ⟨k,hk⟩ : ∃ k, 3*w*i=k+1 := ⟨3*w*i-1,by omega⟩
  rw [show 6*m*w*i=2*m*(3*w*i) by ring,hk] at h
  rw [hk,Nat.div_eq_of_lt_le (k:=k) (by nlinarith) (by nlinarith)]

lemma upper_criterion {q m w i : ℕ} (hw : q+1=6*m*w)
    (odd : i%2=1) (lt : i<2*m) : upperActive q m i ↔ w%2=0 := by
  have h := upper_floor hw odd lt
  have a : w*i%2=w%2 := by rw [Nat.mul_mod,odd,mul_one,Nat.mod_mod]
  rw [mul_assoc] at h
  unfold upperActive
  omega

def upperSeen (q m T : ℕ) := (range (2*m)).filter
  (fun i => i%2=1 ∧ upperActive q m i ∧ q*i<2*m*T)
def upperTriples (q m T : ℕ) := (range (2*m)).filter
  (fun i => i%2=1 ∧ 3*i<2*m ∧ upperActive q m (3*i) ∧ q*(3*i)<2*m*T)

theorem upper_step {q m w T : ℕ} (hm : 4≤m) (four : m%4=0) (hw : q+1=6*m*w)
    (lo : m*q < m*T+q) (check : (upperSeen q m T).card%2=0)
    (second : (upperTriples q m T).card%2=1) :
    2*m*q < 2*m*T+q ∧ w%2=0 := by
  have even : w%2=0 := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<(upperTriples q m T).card by omega)
    simp only [upperTriples,mem_filter] at hi
    exact (upper_criterion hw (by omega) hi.2.2.1).mp hi.2.2.2.1
  have hw' : q+1=3*m*(2*w) := by rw [hw];ring
  have e : upperSeen q m T=seen q m T := by
    ext i
    simp only [upperSeen,seen,mem_filter,mem_range,criterion hm hw']
    by_cases h : i%2=1
    · by_cases a : i<2*m
      · rw [upper_criterion hw h a]
        omega
      · omega
    · omega
  rw [e] at check
  exact ⟨next_cut hm four hw' lo check,even⟩

theorem upper_no_survivor {q T : ℕ} (base : 24 ∣ q+1) (start : 4*q<4*T+q)
    (tests : ∀ k : ℕ, let m := 4*2^k
      6*m ∣ q+1 → (upperSeen q m T).card%2=0 ∧ (upperTriples q m T).card%2=1) :
    False := by
  have chain (k : ℕ) :
      6*(4*2^k)∣q+1 ∧ (4*2^k)*q<(4*2^k)*T+q := by
    induction k with
    | zero => simpa using And.intro base start
    | succ k ih =>
      have z := tests k ih.1
      obtain ⟨w,hw⟩ := ih.1
      have p : 0<2^k := Nat.two_pow_pos k
      have a := upper_step (m:=4*2^k) (by omega) (by omega) hw ih.2 z.1 z.2
      rw [show 4*2^(k+1)=2*(4*2^k) by rw [pow_succ]; ring]
      refine ⟨⟨w/2,?_⟩,a.1⟩
      have e : 2*(w/2)=w := by omega
      rw [hw,show 6*(2*(4*2^k))*(w/2)=6*(4*2^k)*(2*(w/2)) by ring,e]
  have h := Nat.le_of_dvd (show 0<q+1 by omega) (chain (q+1)).1
  have p := Nat.lt_two_pow_self (n:=q+1)
  omega

end FirstPrimes.ThirdStep
#print axioms FirstPrimes.ThirdStep.active
#print axioms FirstPrimes.ThirdStep.all_even
#print axioms FirstPrimes.ThirdStep.next_cut
#print axioms FirstPrimes.ThirdStep.step
#print axioms FirstPrimes.ThirdStep.no_survivor
#print axioms FirstPrimes.ThirdStep.upper_floor
#print axioms FirstPrimes.ThirdStep.upper_criterion
#print axioms FirstPrimes.ThirdStep.upper_step
#print axioms FirstPrimes.ThirdStep.upper_no_survivor
