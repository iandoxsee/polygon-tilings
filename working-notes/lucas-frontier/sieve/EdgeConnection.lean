import PrefixSwitches
import ThirdStep

/-! The two parity inputs to ThirdStep come from the actual folded masks. -/
namespace FirstPrimes.MaskThresholds
open Finset FirstPrimes.ThirdStep

lemma short_bound {q m i T : ℕ} (lt : T<q) (h : q*i<2*m*T) : i<2*m := by
  by_contra! ne
  nlinarith [Nat.mul_le_mul_left q ne,Nat.mul_le_mul_left (2*m) lt.le]

lemma scaled (q m i T : ℕ) :
    (3*q*i < 2*(3*m)*T ↔ q*i<2*m*T) ∧ 3*q*i/(2*(3*m))=q*i/(2*m) := by
  rw [mul_assoc 3 q,show 2*(3*m)=3*(2*m) by ring,mul_assoc 3 (2*m)]
  exact ⟨by omega,Nat.mul_div_mul_left _ _ (by decide : 0<3)⟩

lemma lowerEvents {q T : ℕ} (lt : T<q) (m : ℕ) :
    events (3*q) (3*m) T lower=seen q m T ∧ events (3*q) m T lower=triples q m T := by
  constructor
  · ext i
    simp only [events,seen,allActive,mem_filter,mem_range,lowerParity,(scaled q m i T).1,(scaled q m i T).2]
    by_cases h : q*i<2*m*T
    · have b := short_bound lt h
      omega
    · omega
  · ext i
    simp only [events,triples,mem_filter,mem_range,lowerParity,show 3*q*i=q*(3*i) by ring]
    by_cases h : q*(3*i)<2*m*T
    · have b := short_bound lt h
      omega
    · omega

lemma upperEvents {q T : ℕ} (lt : T<q) (m : ℕ) :
    events (3*q) (3*m) T upper=upperSeen q m T ∧ events (3*q) m T upper=upperTriples q m T := by
  constructor
  · ext i
    simp only [events,upperSeen,upperActive,mem_filter,mem_range,upperParity,
      (scaled q m i T).1,(scaled q m i T).2]
    by_cases h : q*i<2*m*T
    · have b := short_bound lt h
      omega
    · omega
  · ext i
    simp only [events,upperTriples,upperActive,mem_filter,mem_range,upperParity,
      show 3*q*i=q*(3*i) by ring]
    by_cases h : q*(3*i)<2*m*T
    · have b := short_bound lt h
      omega
    · omega

def pattern (q m : ℕ) (S : Finset ℕ) : Prop :=
  bitSum (3*q) (3*m) S=0 ∧ bitSum (3*q) m S=1

theorem lower_iff {q T m : ℕ} (lt : T<q) (odd : q%2=1) (pm : 0<m) (even : m%2=0)
    (size : (segment lower T).card%2=1) :
    pattern q m (segment lower T) ↔ (seen q m T).card%2=0 ∧ (triples q m T).card%2=1 := by
  unfold pattern
  have h {a : ℕ} := odd_prefix (a:=a) lower (N:=3*q) (by omega) (by omega : T<3*q)
  rw [h (by omega : 0<3*m) (by omega) size,h pm even size,
      (lowerEvents lt m).1,(lowerEvents lt m).2]

theorem upper_iff {q T m : ℕ} (lt : T<q) (odd : q%2=1) (pm : 0<m) (even : m%2=0)
    (size : (segment upper T).card%2=1) :
    pattern q m (segment upper T) ↔
      (upperSeen q m T).card%2=0 ∧ (upperTriples q m T).card%2=1 := by
  unfold pattern
  have h {a : ℕ} := odd_prefix (a:=a) upper (N:=3*q) (by omega) (by omega : T<3*q)
  rw [h (by omega : 0<3*m) (by omega) size,h pm even size,
      (upperEvents lt m).1,(upperEvents lt m).2]

lemma start_lower {q T : ℕ} (mod8 : q%8=7) (not3 : q%3≠0)
    (first : (seen q 2 T).card%2=0) (second : (triples q 2 T).card%2=1) :
    24∣q+1 ∧ 4*q<4*T+q := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<(triples q 2 T).card by omega)
  simp only [triples,mem_filter,mem_range] at hi
  have z : i=1 := by omega
  subst i
  refine ⟨?_,by omega⟩
  by_contra a
  have eq : seen q 2 T={3} := by
    ext j
    simp only [seen,allActive,mem_filter,mem_range,mem_singleton]
    by_cases h : j=1
    · subst j; omega
    by_cases g : j=3
    · subst j; omega
    omega
  rw [eq,card_singleton] at first
  omega

lemma start_upper {q T : ℕ} (mod8 : q%8=7)
    (first : (upperSeen q 2 T).card%2=0) (second : (upperTriples q 2 T).card%2=1) :
    24∣q+1 ∧ 4*q<4*T+q := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<(upperTriples q 2 T).card by omega)
  simp only [upperTriples,mem_filter,mem_range,upperActive] at hi
  have z : i=1 := by omega
  subst i
  refine ⟨?_,by omega⟩
  by_contra a
  have eq : upperSeen q 2 T={3} := by
    ext j
    simp only [upperSeen,upperActive,mem_filter,mem_range,mem_singleton]
    by_cases h : j=1
    · subst j; omega
    by_cases g : j=3
    · subst j; omega
    omega
  rw [eq,card_singleton] at first
  omega

theorem lower_impossible {q T : ℕ} (lt : T<q) (mod8 : q%8=7) (not3 : q%3≠0)
    (size : (segment lower T).card%2=1)
    (masks : ∀ k : ℕ, pattern q (2*2^k) (segment lower T)) : False := by
  have init := (lower_iff lt (by omega) (by decide : 0<2) (by decide) size).mp
    (by simpa using masks 0)
  obtain ⟨b,t⟩ := start_lower mod8 not3 init.1 init.2
  refine no_survivor (by omega) t ?_
  intro k _ _
  have h := Nat.two_pow_pos k
  exact (lower_iff lt (by omega) (by omega : 0<4*2^k) (by omega) size).mp
    (by rw [show 4*2^k=2*2^(k+1) by ring];exact masks (k+1))

theorem upper_impossible {q T : ℕ} (lt : T<q) (mod8 : q%8=7)
    (size : (segment upper T).card%2=1)
    (masks : ∀ k : ℕ, pattern q (2*2^k) (segment upper T)) : False := by
  have init := (upper_iff lt (by omega) (by decide : 0<2) (by decide) size).mp
    (by simpa using masks 0)
  obtain ⟨b,t⟩ := start_upper mod8 init.1 init.2
  refine upper_no_survivor b t ?_
  intro k _ _
  have h := Nat.two_pow_pos k
  exact (upper_iff lt (by omega) (by omega : 0<4*2^k) (by omega) size).mp
    (by rw [show 4*2^k=2*2^(k+1) by ring];exact masks (k+1))
end FirstPrimes.MaskThresholds
