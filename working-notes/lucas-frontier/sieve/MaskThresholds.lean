import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A switch-count formula for any finite subset of the residue interval.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.MaskThresholds
open Finset

def folded (N y : ℕ) := min (y%N) (N-y%N)
def mask (N a x : ℕ) := folded N (a*x)%2
def bitSum (N a : ℕ) (S : Finset ℕ) := (∑ x∈S, mask N a x)%2

lemma rounding {N y : ℕ} (odd : N%2=1) (even : y%2=0) :
    folded N y%2=(y+N/2)/N%2 := by
  have p : 0<N := by omega
  have r := Nat.mod_lt y p
  have a : y%2=(y%N+N*(y/N))%2 := by rw [Nat.mod_add_div]
  rw [Nat.add_mod,Nat.mul_mod,odd,one_mul,Nat.mod_mod] at a
  have h : (y+N/2)/N = (y%N+N/2)/N + y/N := by
    rw [←Nat.add_mul_div_left _ _ p,add_right_comm,Nat.mod_add_div]
  rw [h]
  unfold folded
  by_cases b : y%N+N/2<N
  · rw [Nat.div_eq_of_lt b]
    omega
  · have t : (y%N+N/2)/N=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [t]
    omega

lemma count_odd (k : ℕ) : ((range (2*k)).filter (fun i => i%2=1)).card=k := by
  conv_rhs => rw [←card_range k]
  -- Keep the domain explicit so rewriting the cardinal does not affect the bound.
  symm
  apply card_bij (fun i _ => 2*i+1)
  · intro i hi
    simp only [mem_range,mem_filter] at *
    omega
  · intro i _ j _ e; omega
  · intro i hi
    simp only [mem_range,mem_filter] at *
    exact ⟨i/2,by omega,by omega⟩

lemma below {N i : ℕ} (odd : N%2=1) (hi : i%2=1) (y : ℕ) :
    N*i < 2*y ↔ i < 2*((y+N/2)/N) := by
  let k := (y+N/2)/N
  have p : 0<N := by omega
  have l : k*N≤y+N/2 := Nat.div_mul_le_self _ _
  have u : y+N/2<(k+1)*N := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self k)
  have h : N=2*(N/2)+1 := by omega
  change N*i<2*y ↔ i<2*k
  constructor
  · intro e
    by_contra! ne
    have := Nat.mul_le_mul_left N (show 2*k+1≤i by omega)
    nlinarith
  · intro e
    have := Nat.mul_le_mul_left N (show i+1≤2*k by omega)
    nlinarith

lemma point {N a x : ℕ} (odd : N%2=1) (even : a%2=0) (hx : x<N) :
    mask N a x=((range (2*a)).filter (fun i => i%2=1 ∧ N*i<2*a*x)).card%2 := by
  have p : 0<N := by omega
  have ax : (a*x)%2=0 := by rw [Nat.mul_mod,even,zero_mul,Nat.zero_mod]
  rw [mask,rounding odd ax,←count_odd ((a*x+N/2)/N)]
  have k : (a*x+N/2)/N≤a := by
    have t : (a*x+N/2)/N<a+1 := (Nat.div_lt_iff_lt_mul p).mpr (by nlinarith [show N/2<N by omega,Nat.mul_le_mul_left a hx.le])
    omega
  have e : ((range (2*((a*x+N/2)/N))).filter (fun i => i%2=1)) =
      ((range (2*a)).filter (fun i => i%2=1 ∧ N*i<2*a*x)) := by
    ext i
    simp only [mem_filter,mem_range]
    by_cases h : i%2=1
    · rw [mul_assoc 2 a x,below odd h]
      omega
    · omega
  rw [e]

def higher (N a i : ℕ) (S : Finset ℕ) := (S.filter (fun x => N*i<2*a*x)).card

def switches (N a : ℕ) (S : Finset ℕ) :=
  (range (2*a)).filter (fun i => i%2=1 ∧ higher N a i S%2=1)

/-- Mask parity equals switch parity. There is no sieving, primality or shape
hypothesis on S, only the interval bound. -/
theorem switch_count {N a : ℕ} (odd : N%2=1) (even : a%2=0) (S : Finset ℕ)
    (short : ∀ x∈S, x<N) :
    bitSum N a S=(switches N a S).card%2 := by
  let F := fun x i => if i%2=1 ∧ N*i<2*a*x then 1 else 0
  calc
    _ = (∑ x∈S, ∑ i∈range (2*a), F x i)%2 := by
      rw [sum_nat_mod S 2 (fun x => ∑ i∈range (2*a),F x i)]
      apply congrArg (· % 2)
      apply sum_congr rfl
      intro x hx
      rw [point odd even (short x hx),card_filter]
    _ = (∑ i∈range (2*a), (∑ x∈S,F x i)%2)%2 := by rw [sum_comm,sum_nat_mod _ 2 (fun i => ∑ x∈S,F x i)]
    _ = _ := by
      rw [switches,card_filter]
      apply congrArg (· % 2)
      apply sum_congr rfl
      intro i _
      by_cases o : i%2=1
      · simp only [F,and_iff_right o,←card_filter,higher]
        split <;> omega
      · simp [F,o]
end FirstPrimes.MaskThresholds
