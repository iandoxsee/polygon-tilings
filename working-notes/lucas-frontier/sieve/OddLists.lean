import EdgeConnection

/-! Odd-length lists cannot satisfy the prescribed raw folded signs.
The RHS uses the usual quadratic supplementary laws as explicit residue bits. -/
namespace FirstPrimes.MaskThresholds
open Finset

lemma half_value {N x : ℕ} (odd : N%2=1) (hx : x<N) :
    folded N ((N+1)/2*x) = if x%2=0 then x/2 else (N-x)/2 := by
  have eq : 2*((N+1)/2)=N+1 := by omega
  by_cases h : x%2=0
  · obtain ⟨i,e⟩ := Nat.dvd_of_mod_eq_zero h
    subst x
    have t : (N+1)/2*(2*i)=i+i*N := by
      rw [←mul_assoc,mul_comm _ 2,eq]
      ring
    unfold folded
    rw [t,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : i<N)]
    split <;> omega
  · obtain ⟨i,e⟩ : ∃ i, x=2*i+1 := ⟨x/2,by omega⟩
    subst x
    have t : (N+1)/2*(2*i+1)=i+(N+1)/2+i*N := by
      rw [mul_add,←mul_assoc,mul_comm _ 2,eq]
      ring
    unfold folded
    rw [t,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : i+(N+1)/2<N)]
    split <;> omega

lemma half_add {q x : ℕ} (odd : q%2=1) (hx : x<q) :
    (mask (3*q) ((3*q+1)/2) x + mask (3*q) (3*((3*q+1)/2)) x)%2 = mask (3*q) 1 x := by
  have o : 3*q%2=1 := by omega
  unfold mask
  rw [half_value o (by omega : x<3*q),mul_comm 3 ((3*q+1)/2),mul_assoc,
    half_value o (by omega : 3*x<3*q),one_mul]
  unfold folded
  rw [Nat.mod_eq_of_lt (by omega : x<3*q)]
  split_ifs <;> omega

lemma half_bits {q : ℕ} (odd : q%2=1) (S : Finset ℕ) (short : ∀ i∈S,i<q) :
    (bitSum (3*q) ((3*q+1)/2) S + bitSum (3*q) (3*((3*q+1)/2)) S)%2 =
      bitSum (3*q) 1 S := by
  unfold bitSum
  rw [←Nat.add_mod,←sum_add_distrib,sum_nat_mod S 2 (fun i =>
    mask (3*q) ((3*q+1)/2) i + mask (3*q) (3*((3*q+1)/2)) i)]
  apply congrArg (·%2)
  exact sum_congr rfl (fun i h => half_add odd (short i h))

lemma constant {q : ℕ} (odd : q%2=1) (S : Finset ℕ) (allowed : ∀ i∈S,i%3≠0) :
    bitSum (3*q) q S=S.card%2 := by
  have a (i : ℕ) (hi : i∈S) : mask (3*q) q i=1 := by
    unfold mask folded
    rw [mul_comm 3 q,Nat.mul_mod_mul_left]
    have := allowed i hi
    have e : i%3=1 ∨ i%3=2 := by omega
    rcases e with h|h <;> rw [h] <;> omega
  unfold bitSum
  rw [sum_congr (s₂:=S) rfl a,sum_const]
  simp

def minusBit (q : ℕ) := if q%4=3 then 1 else 0
def twoBit (q : ℕ) := if q%8=3 ∨ q%8=5 then 1 else 0

structure Tests (q E : ℕ) (S : Finset ℕ) : Prop where
  constant : bitSum (3*q) q S=E*minusBit q
  one : bitSum (3*q) 1 S=E*minusBit q
  half : bitSum (3*q) ((3*q+1)/2) S=E*minusBit q
  triple_half : bitSum (3*q) (3*((3*q+1)/2)) S=E*twoBit q
  powers : ∀ k : ℕ, bitSum (3*q) (2*2^k) S=E*minusBit q
  triples : ∀ k : ℕ, bitSum (3*q) (3*(2*2^k)) S=E*twoBit q

theorem reduce_odd {q E : ℕ} {S : Finset ℕ} (odd : q%2=1) (short : ∀ i∈S,i<q)
    (allowed : ∀ i∈S,i%3≠0) (size : S.card%2=1) (tests : Tests q E S) :
    q%8=7 ∧ E=1 ∧ ∀ k : ℕ, pattern q (2*2^k) S := by
  have h := half_bits odd S short
  have e := tests.constant
  rw [constant odd S allowed,size] at e
  rw [tests.half,tests.triple_half,tests.one,←e] at h
  have a : E=1 ∧ q%4=3 := by
    unfold minusBit at e
    split at e <;> simp only [mul_one,mul_zero] at e <;> omega
  have b : twoBit q=0 ∧ q%8=7 := by
    rw [a.1,one_mul] at h
    unfold twoBit at *
    split_ifs at *; omega
  refine ⟨b.2,a.1,?_⟩
  intro k
  rw [pattern,tests.triples,tests.powers,b.1,mul_zero,←e]
  exact ⟨rfl,rfl⟩

theorem odd_list_impossible {q E T : ℕ} (odd : q%2=1) (not3 : q%3≠0) (lt : T<q)
    (S : Finset ℕ) (which : S=segment lower T ∨ S=segment upper T)
    (size : S.card%2=1) (tests : Tests q E S) : False := by
  have short (i : ℕ) (hi : i∈S) : i<q := by
    rcases which with rfl|rfl <;> have := mem_range.mp (mem_filter.mp hi).1 <;> omega
  have allowed (i : ℕ) (hi : i∈S) : i%3≠0 := by
    rcases which with rfl|rfl
    · exact (mem_filter.mp hi).2
    · have a : i%6=1 ∨ i%6=5 := (mem_filter.mp hi).2
      omega
  obtain ⟨h,_,p⟩ := reduce_odd odd short allowed size tests
  rcases which with rfl|rfl
  · exact lower_impossible lt h not3 size p
  · exact upper_impossible lt h size p
end FirstPrimes.MaskThresholds
