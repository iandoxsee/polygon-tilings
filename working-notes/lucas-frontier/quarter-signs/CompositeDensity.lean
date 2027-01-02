import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Granville.CompositeDensity
open Finset

/-- A zero vector sum cannot have a coordinate supported by just one summand. -/
theorem companion {I : Type*} (terms : Finset I) (coeff : I → ZMod 2)
    (i : I) (hi : i ∈ terms) (active : coeff i ≠ 0)
    (cancel : ∑ j ∈ terms, coeff j = 0) :
    ∃ j ∈ terms, j ≠ i ∧ coeff j ≠ 0 := by
  classical
  by_contra! h
  rw [← sum_erase_add _ _ hi, sum_eq_zero (s := terms.erase i) (fun j hj =>
      h j (mem_erase.mp hj).2 (mem_erase.mp hj).1), zero_add] at cancel
  exact active cancel

/-- The two exceptional zeros and at most one solution of the ratio equation. -/
theorem three {K : Type*} [Field K] {s t g : K} (diff : s ≠ t)
    (S : Finset K)
    (h : ∀ x ∈ S, x+s=0 ∨ x+t=0 ∨ x+s=g*(x+t)) : S.card ≤ 3 := by
  classical
  have sub : S ⊆ ({-s,-t,(g*t-s)/(1-g)} : Finset K) := by
    intro x hx
    simp only [mem_insert, mem_singleton]
    rcases h x hx with e|e|e
    · exact Or.inl (eq_neg_of_add_eq_zero_left e)
    · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left e))
    · have hn : 1-g ≠ 0 := by
        intro he
        rw [← sub_eq_zero.mp he,one_mul] at e
        exact diff (add_left_cancel e)
      right; right
      apply (eq_div_iff hn).2
      calc
        x*(1-g) = (x+s)-s-g*x := by ring
        _ = g*t-s := by rw [e]; ring
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ (by simp)))))

/-- Count candidates with a collision, using a union of local Cartesian products.
    The code records the two summands and multiplier (or quadratic pattern). -/
theorem boxes {C I Y M : Type*} [DecidableEq I]
    (bad : Finset C) (primes : Finset I) (codes : Finset M)
    (localSet : M → I → Finset Y)
    (res : C → (i : I) → i ∈ primes → Y)
    (hinj : Function.Injective res)
    (cover : ∀ c ∈ bad, ∃ m ∈ codes, ∀ i (hi : i ∈ primes),
      res c i hi ∈ localSet m i)
    (bound : I → ℕ) (hb : ∀ m ∈ codes, ∀ i ∈ primes, (localSet m i).card ≤ bound i) :
    bad.card ≤ codes.card * ∏ i ∈ primes, bound i := by
  classical
  let block := fun m => primes.pi (localSet m)
  have sub : Set.MapsTo res ↑bad ↑(codes.biUnion block) := by
    intro c hc
    obtain ⟨m,hm,H⟩ := cover c hc
    exact mem_biUnion.mpr ⟨m,hm,mem_pi.mpr H⟩
  calc
    bad.card ≤ (codes.biUnion block).card := card_le_card_of_injOn res sub hinj.injOn
    _ ≤ ∑ m ∈ codes, (block m).card := card_biUnion_le
    _ ≤ ∑ _m ∈ codes, ∏ i ∈ primes, bound i := by
      apply sum_le_sum
      intro m hm
      rw [show block m = _ from rfl, card_pi]
      exact prod_le_prod (hb m hm)
    _ = _ := by simp

/-- A sufficiently large set passing the sign and descent tests must escape. -/
theorem joint {C : Type*} (accepted : Finset C) (obstruction : C → Prop)
    (B : ℕ) (small : ∀ S : Finset C, (∀ c ∈ S, ¬obstruction c) → S.card ≤ B)
    (h : B < accepted.card) : ∃ c ∈ accepted, obstruction c := by
  by_contra! no
  exact (Nat.not_le_of_lt h) (small accepted no)

/-- If all deletions in a window are clustered, taking two separated
    Jacobsthal intervals guarantees a surviving unit. -/
theorem twoWindows (unit deleted : ℤ → Prop) (a m : ℤ) (_hm : 0 < m)
    (supply : ∀ b : ℤ, ∃ x, b ≤ x ∧ x < b+m ∧ unit x)
    (cluster : ∀ x y, a ≤ x → x ≤ y → y < a+2*m+4 →
      deleted x → deleted y → y-x ≤ 4) :
    ∃ x, a ≤ x ∧ x < a+2*m+4 ∧ unit x ∧ ¬ deleted x := by
  obtain ⟨x,hx,hx',ux⟩ := supply a
  obtain ⟨y,hy,hy',uy⟩ := supply (a+m+4)
  by_cases hd : deleted x
  · refine ⟨y,by omega,by omega,uy,fun h => ?_⟩
    have := cluster x y hx (by omega) (by omega) hd h
    omega
  · exact ⟨x,hx,by omega,ux,hd⟩

/-- Away from the two excluded zeros the ratio is injective,
    even if the target is a whole quadratic coset. -/
theorem ratio {K : Type*} [Field K] {s t : K} (diff : s ≠ t)
    (S T : Finset K)
    (h : ∀ x ∈ S, x+t ≠ 0 ∧ (x+s)/(x+t) ∈ T) :
    S.card ≤ T.card := by
  refine card_le_card_of_injOn (fun x => (x+s)/(x+t)) (fun x hx => (h x hx).2) ?_
  intro x hx y hy he
  have hz := (div_eq_div_iff (h x hx).1 (h y hy).1).mp he
  have fact : (s-t)*(y-x) = 0 := by
    rw [show (s-t)*(y-x) = (x+s)*(y+t)-(y+s)*(x+t) by ring,hz,sub_self]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr diff))).symm

/-- For interpolation with epsilon=1/(m+1), the first estimate is
    used m times and the second once. All denominators stay cleared. -/
theorem combine (z total r a b m : ℕ)
    (one : z*r ≤ a*total) (two : z ≤ b) :
    z^(m+1)*r^m ≤ (a*total)^m*b := by
  calc
    _ = (z*r)^m * z := by rw [pow_succ,mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left one m) two

/-- Any two deleted labels in a short interval differ by at most four,
    given a common modulus and their small signed offsets. -/
theorem clusterBound (x y s t q : ℤ) (_ord : x ≤ y)
    (hs : -8 ≤ s ∧ s ≤ 8) (ht : -8 ≤ t ∧ t ≤ 8)
    (short : 4*(y-x)+16 < q)
    (hx : q ∣ 4*x+s) (hy : q ∣ 4*y+t) : y-x ≤ 4 := by
  have hd := dvd_sub hy hx
  by_contra! big
  have pos : 0 < 4*y+t-(4*x+s) := by omega
  have := Int.le_of_dvd pos hd
  omega

end Granville.CompositeDensity
open Granville.CompositeDensity
#print axioms companion
#print axioms three
#print axioms boxes
#print axioms joint
#print axioms twoWindows

#print axioms ratio
#print axioms combine
#print axioms clusterBound
