import MaskThresholds
namespace FirstPrimes.MaskThresholds
open Finset

def segment (P : ℕ → Prop) [DecidablePred P] (T : ℕ) :=
  (range (T+1)).filter P

lemma segment_step (P : ℕ → Prop) [DecidablePred P] (T : ℕ) :
    (segment P (T+1)).card=(segment P T).card+(if P (T+1) then 1 else 0) := by
  unfold segment
  rw [card_filter,card_filter,sum_range_succ]

lemma higher_iff {N a i T : ℕ} (ha : 0<a)
    (P : ℕ → Prop) [DecidablePred P] (odd : (segment P T).card%2=1) :
    higher N a i (segment P T)%2=1 ↔ N*i<2*a*T ∧ (segment P (N*i/(2*a))).card%2=0 := by
  have p : 0<2*a := by omega
  unfold higher
  by_cases lt : N*i<2*a*T
  · have t : N*i/(2*a)<T := (Nat.div_lt_iff_lt_mul p).mpr (by rw [mul_comm T];exact lt)
    have f := filter_card_add_filter_neg_card_eq_card (s:=segment P T) (fun j => N*i<2*a*j)
    have eq : (segment P T).filter (fun j => ¬N*i<2*a*j)=segment P (N*i/(2*a)) := by
      ext j
      simp only [segment,mem_filter,mem_range,not_lt]
      rw [mul_comm (2*a) j,←Nat.le_div_iff_mul_le p]
      constructor
      · exact fun h => ⟨by omega,h.1.2⟩
      · exact fun h => ⟨⟨by omega,h.2⟩,by omega⟩
    rw [eq] at f
    omega
  · have eq : (segment P T).filter (fun j => N*i<2*a*j)=∅ := by
      ext j
      simp only [segment,mem_filter,mem_range,notMem_empty,iff_false]
      rintro ⟨⟨x,_⟩,h⟩
      exact lt (h.trans_le (Nat.mul_le_mul_left (2*a) (by omega)))
    rw [eq,card_empty]
    omega

def events (N a T : ℕ) (P : ℕ → Prop) [DecidablePred P] :=
  (range (2*a)).filter (fun i =>
    i%2=1 ∧ N*i<2*a*T ∧ (segment P (N*i/(2*a))).card%2=0)

theorem odd_prefix {N a T : ℕ} (P : ℕ → Prop) [DecidablePred P] (odd : N%2=1)
    (short : T<N) (ha : 0<a) (even : a%2=0) (size : (segment P T).card%2=1) :
    bitSum N a (segment P T)=(events N a T P).card%2 := by
  rw [switch_count odd even _ (by
    intro i hi
    have b := mem_range.mp (mem_filter.mp hi).1
    omega)]
  unfold switches events
  simp only [higher_iff ha P size]

def lower (i : ℕ) : Prop := i%3≠0
def upper (i : ℕ) : Prop := i%6=1 ∨ i%6=5
instance (i : ℕ) : Decidable (lower i) := by unfold lower; infer_instance
instance (i : ℕ) : Decidable (upper i) := by unfold upper; infer_instance

lemma lowerParity (T : ℕ) :
    (segment lower T).card%2=0 ↔ T%3≠1 := by
  induction T with
  | zero => decide
  | succ t ih =>
    rw [segment_step]
    unfold lower at *
    split <;> omega

lemma upperParity (T : ℕ) :
    (segment upper T).card%2=0 ↔ T%6=0 ∨ T%6=5 := by
  induction T with
  | zero => decide
  | succ t ih =>
    rw [segment_step]
    unfold upper at *
    split <;> omega
end FirstPrimes.MaskThresholds
