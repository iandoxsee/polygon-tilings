import LiftRows
import SplitUniform

/-! The uniform argument starting with the individual traces of §3.
The open step is constructing the traces from a Lucas failure.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitFamilies
open Finset LiftRows FiniteTwo LargeTwo SplitLucas
variable {K : Type*} [Field K] [CharP K 2]
variable {M N E D₀ a k j : ℕ} {double delta : Bool}

def Common (K : Type*) [Field K] (M N a : ℕ) (double delta : Bool) : Prop :=
  let e := max 4 (2^a)
  ∃ c : K, ∀ l, allowed a e double l → ∀ j : ℕ, j.Coprime N →
    test M (M/N) j (row e l double delta) = c

omit [CharP K 2] in
theorem rows (h : Common K M N a double delta) :
    Rows K M (M/N) N a double delta := by
  obtain ⟨_,eq⟩ := h
  exact fun l hl j hj => (eq l hl j hj).trans (eq l hl 1 (by simp)).symm

theorem atom_bit (K : Type*) [Field K] [CharP K 2] (om : Odd M) (N E k j : ℕ) :
    test M (M/N) j (atom E k : K → K) = bit K M N E k j := by
  let r := j*(M/N)
  have perm := OddRaw.square_perm om (fun t : K => t^(r*((M+1)/2)) * atom E k t)
  rw [test,bit_eq,mul_comm (M/N) j]
  have shape (t : K) :
      ((t^r + t^(r*((M+1)/2))) / (1+t^E)) * t^k =
      t^r * atom E k t + t^(r*((M+1)/2)) * atom E k t := by
    rw [← add_mul, atom, div_mul_eq_mul_div, mul_div_assoc]
  simp only [← show r = j*(M/N) from rfl, shape, mul_add, sum_add_distrib]
  congr 1
  refine Eq.trans ?_ perm
  apply sum_congr rfl
  intro t ht
  have eq : (t^2)^(r*((M+1)/2)) = t^r := by
    rw [← pow_mul, pow_mul', half_square (isPrimitiveRoot_of_mem_primitiveRoots ht) om]
  rw [eq]

theorem to_uniform {b : ℕ} (on : Odd M) (hm : 1 < M)
    (h : Common K M N a double delta) (pow : E=2^b) (big : 2 ≤ b)
    (rel : a = if double then b+1 else b) :
    Uniform K M N E := by
  obtain ⟨c,all⟩ := h
  have he : 4 ∣ E := by rw [pow]; exact pow_dvd_pow 2 big
  have low : 2 ≤ a := by split at rel <;> omega
  have eq : max 4 (2^a) = 2^a := max_eq_right (Nat.pow_le_pow_right (by decide : 0 < 2) low)
  simp only [eq, allowed, if_neg (show a ≠ 0 by omega), if_neg (show a ≠ 1 by omega)] at all
  refine ⟨c,?_⟩
  intro k ok lk j _ _ hj
  rw [← atom_bit K on]
  cases double
  · obtain ⟨l,ol,lt,hit⟩ := single_slots he delta lk ok
    have e : 2^a = E := by simp [rel,pow]
    simp only [e, Bool.false_eq_true, if_false] at all
    have hr : (row E l false delta : K → K) = atom E k := by
      funext x; simp only [row,Bool.false_eq_true, if_false,hit]
    rw [← hr]; exact all l ⟨ol,lt⟩ j hj.symm
  · obtain ⟨l,ol,lt,hit⟩ := double_slots he lk ok
    have e : 2^a = 2*E := by simp [rel,pow,pow_succ']
    simp only [e, if_true,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at all
    refine Eq.trans ?_ (all l ⟨ol,lt⟩ j hj.symm)
    have fold' (x : K) (hx : IsPrimitiveRoot x M) :
        atom E k x = atom (2*E) (slot (2*E) l (2*E/4)) x +
          atom (2*E) (slot (2*E) l (3*(2*E/4))) x := by
      have cop : M.Coprime E := by rw [pow]; exact (Nat.coprime_two_right.mpr on).pow_right b
      unfold atom
      rcases hit with ⟨a1,a2⟩|⟨a1,a2⟩
      · rw [a1,a2,← add_div,combine hx hm cop]
      · rw [a1,a2,add_comm (x^(k+E) / _),← add_div,combine hx hm cop]
    apply sum_congr rfl
    intro t ht
    have rt := isPrimitiveRoot_of_mem_primitiveRoots ht
    rw [fold' t rt, fold' _ (rt.pow_of_coprime 2 (Nat.coprime_two_left.mpr on))]
    rfl

def reduced (a : ℕ) (dbl : Bool) := if dbl then a-1 else a
def firstIndex (dbl : Bool) := if dbl then 25 else 13
def parameter (D₀ : ℕ) (dbl : Bool) (u : ℤ) : ℤ :=
  4 * (if dbl then 2 else 1) * D₀ * u^2

/-- The direct input from (5), and (9) in the pure power-of-two case. -/
def Observations (K : Type*) [Field K] (a N D₀ : ℕ) (dbl : Bool) : Prop :=
  let L := conductor N D₀
  (∃ z : K, IsPrimitiveRoot z L) ∧
    if N = 1 then Required K L N (2^(reduced a dbl))
    else ∃ delta : Bool, Common K L N a dbl delta

theorem lower (h : firstIndex double ≤ 2^a*N) :
    12 < 2^(reduced a double)*N := by
  cases double
  · exact h
  · cases a with
    | zero => exact lt_of_lt_of_le (by decide : 12 < 25) h
    | succ i =>
      change 25 ≤ 2^(i+1)*N at h
      rw [pow_succ', mul_assoc] at h
      change 12 < 2^i*N
      omega

theorem incompatible [NeZero N] (on : Odd N) (hd : D₀=1 ∨ D₀=3)
    (lo : firstIndex double ≤ 2^a*N) : ¬Observations K a N D₀ double := by
  rintro ⟨⟨z,hz⟩,obs⟩
  have reduced_lo := lower lo
  apply SplitUniform.impossible (K:=K) on hd rfl reduced_lo
  refine ⟨⟨z,hz⟩,?_⟩
  by_cases eq : N = 1
  · rw [if_pos eq] at obs
    exact ⟨fun h => by omega,fun _ => obs⟩
  rw [if_neg eq] at obs
  obtain ⟨delta,h⟩ := obs
  have odd : Odd (conductor N D₀) := by
    rw [conductor, if_neg eq]
    have od : Odd D₀ := by rcases hd with rfl|rfl <;> decide
    exact Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr
      (on.mul od)).of_dvd_left (Nat.lcm_dvd_mul _ _))
  have hm : 1 < conductor N D₀ := by
    have l : 1 < N := by have := on.pos; omega
    apply lt_of_lt_of_le l
    apply Nat.le_of_dvd odd.pos
    rw [conductor, if_neg eq]
    exact Nat.dvd_lcm_left _ _
  refine ⟨fun _ => LiftRows.raw odd hm (rows h), ?_⟩
  intro small
  have big : 2 ≤ reduced a double := by
    by_contra! lt
    have ub := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
    have := Nat.mul_le_mul (show 2^(reduced a double) ≤ 2 by
      have : reduced a double = 0 ∨ reduced a double = 1 := by omega
      rcases this with t|t <;> rw [t] <;> decide) small
    omega
  have rel : a = if double then reduced a double + 1 else reduced a double := by
    unfold reduced at *
    cases double <;> simp at * ; omega
  rw [Required, if_neg eq]
  exact to_uniform odd hm h rfl big rel

/-- This is the missing arithmetic transfer, with no assumption about
the number, sizes or exponents of the prime factors of the index. -/
def Transfer (K : Type*) [Field K] (P Q : ℤ) (D₀ : ℕ) (dbl : Bool) : Prop :=
  ∀ a N : ℕ, Odd N → 12 < 2^a*N →
    EvenOutside (CyclotomicValuation.signedPart P (-Q) (2^a*N)) (2^a*N) →
      Observations K a N D₀ dbl

/-- Conditional theorem for the four positive families. The input
'transfer' is not yet constructed from the other hypotheses. -/
theorem conditional {P Q u : ℤ} (hd : D₀=1 ∨ D₀=3) (_hu : Odd u)
    (shape : Q = parameter D₀ double u) (co : P.gcd Q = 1)
    (disc : 4*Q < P^2) (transfer : Transfer K P Q D₀ double)
    (n : ℕ) (lo : firstIndex double ≤ n) : Witness P Q n := by
  have q4 : 4 ∣ Q := by
    rw [shape, parameter, mul_assoc, mul_assoc]
    exact dvd_mul_right _ _
  have hp : P ≠ 0 := by
    intro zero
    rw [zero,zero_pow (by decide : 2 ≠ 0)] at disc
    have nn : 0 ≤ Q := by rw [shape, parameter]; split <;> positivity
    omega
  have hn : 12 < n := lt_of_lt_of_le (by cases double <;> decide : 12 < firstIndex double) lo
  obtain ⟨i,m,om,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  letI : NeZero m := ⟨om.pos.ne'⟩
  by_contra fail
  exact incompatible om hd lo (transfer i m om hn
    (outside co hp disc (dvd_trans (by decide) q4) (by omega) fail))

#print axioms atom_bit
#print axioms to_uniform
#print axioms incompatible
#print axioms conditional
end FirstPrimes.SplitFamilies
