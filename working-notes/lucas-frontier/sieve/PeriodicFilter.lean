import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Two discrete differences of a periodic coprimality filter.
We use only elementary divisibility, including at the prime two. -/
namespace FirstPrimes.PeriodicFilter
open Finset
abbrev Bit := ZMod 2
def unitBit (a : ℕ) (x : ℤ) : Bit :=
  if a.Coprime x.natAbs then 1 else 0

def flat (f : ℤ → Bit) (j k : ℤ) : Prop :=
  ∀ x : ℤ, f (x+j+k) - f (x+j) = f (x+k) - f x

variable {a p r j k : ℕ} {f : ℤ → Bit}

lemma flat.swap {b c : ℤ} (h : flat f b c) : flat f c b := by
  intro x
  rw [add_right_comm x c b, sub_eq_iff_eq_add, ← sub_add_cancel (f (x+b+c)) (f (x+b)),
    h x]
  ring

lemma flat.scale {b c : ℤ} (h : flat f b c) (t : ℕ) : flat f (b*t) c := by
  intro x
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc,h (x+b*t),ih]

lemma flat.scale_right {b c : ℤ} (h : flat f b c) (t : ℕ) : flat f b (c*t) :=
  (h.swap.scale t).swap

lemma missing (ha : Squarefree a) (hj : ¬a ∣ j) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ ¬ p ∣ j := by
  by_contra! fail
  apply hj
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro s t ps h
  match t with
  | 0 => simp
  | 1 =>
    rw [pow_one] at h ⊢
    exact fail s ps h
  | t+2 =>
    have sq : s^2 ∣ a := (pow_dvd_pow s (by omega : 2 ≤ t+2)).trans h
    rw [pow_two] at sq
    exact (Nat.squarefree_iff_prime_squarefree.mp ha _ ps sq).elim

lemma miss_own (ha : Squarefree a) (hp : p.Prime) (pa : p ∣ a) (hj : ¬p ∣ j) :
    ¬p ∣ j*(a/p) := by
  intro h
  exact Nat.squarefree_iff_prime_squarefree.mp ha _ hp
    ((Nat.dvd_div_iff_mul_dvd pa).mp ((hp.dvd_mul.mp h).resolve_left hj))

lemma hit_others (hp : p.Prime) (pa : p ∣ a) (hr : r.Prime) (ra : r ∣ a)
    (ne : p ≠ r) (j : ℕ) : p ∣ j*(a/r) :=
  dvd_mul_of_dvd_right ((Nat.dvd_div_iff_mul_dvd ra).mpr
    (Nat.Prime.dvd_mul_of_dvd_ne (Ne.symm ne) hr hp ra pa)) _

lemma zero_of_div (hp : p.Prime) (pa : p ∣ a) {x : ℕ} (hx : p ∣ x) :
    unitBit a (x:ℤ) = 0 := by
  have hn : ¬a.Coprime x := Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,pa,hx⟩
  simp [unitBit,hn]

lemma at_corner (ha : Squarefree a) (hp : p.Prime) (pa : p ∣ a) (hr : r.Prime)
    (ra : r ∣ a) (ne : p ≠ r) (hj : ¬p ∣ j) (hk : ¬r ∣ k) :
    unitBit a (↑(p*r+j*(a/p)+k*(a/r) : ℕ)) = 1 := by
  suffices c : a.Coprime (p*r+j*(a/p)+k*(a/r)) by rw [unitBit,Int.natAbs_natCast,if_pos c]
  apply Nat.coprime_of_dvd
  intro t pt ta
  by_cases e : t=p
  · subst t
    rw [Nat.dvd_add_left (hit_others hp pa hr ra ne k),Nat.dvd_add_right (dvd_mul_right p r)]
    exact miss_own ha hp pa hj
  by_cases d : t=r
  · subst t
    rw [Nat.dvd_add_right (dvd_add (dvd_mul_left r p) (hit_others hr ra hp pa (Ne.symm ne) j))]
    exact miss_own ha hr ra hk
  rw [Nat.dvd_add_left (hit_others pt ta hr ra d k),Nat.dvd_add_left (hit_others pt ta hp pa e j),
    pt.dvd_mul,Nat.prime_dvd_prime_iff_eq pt hp,Nat.prime_dvd_prime_iff_eq pt hr]
  exact not_or.mpr ⟨e,d⟩

lemma at_double (ha : Squarefree a) (hp : p.Prime) (pa : p ∣ a)
    (hj : ¬p ∣ 2*j) : unitBit a (↑(p+j*(a/p)+j*(a/p) : ℕ)) = 1 := by
  suffices c : a.Coprime (p+j*(a/p)+j*(a/p)) by rw [unitBit,Int.natAbs_natCast,if_pos c]
  apply Nat.coprime_of_dvd
  intro t pt ta
  by_cases e : t=p
  · subst t
    rw [add_assoc,← two_mul,← mul_assoc,Nat.dvd_add_right (dvd_refl p)]
    exact miss_own ha hp pa hj
  rw [Nat.dvd_add_left (hit_others pt ta hp pa e j),Nat.dvd_add_left (hit_others pt ta hp pa e j)]
  exact mt (Nat.prime_dvd_prime_iff_eq pt hp).mp e

lemma flat.nat {b c : ℕ} (h : flat f b c) (x t u : ℕ) :
    f (↑(x+b*t+c*u : ℕ)) - f (↑(x+b*t : ℕ)) =
    f (↑(x+c*u : ℕ)) - f (x:ℤ) := by
  push_cast
  exact ((h.scale t).scale_right u) x

/-- A coarse four-point relation cannot hold everywhere. The unequal
treatment of the two steps is deliberate. -/
theorem mixed (ha : Squarefree a) (hj : ¬a ∣ 2*j) (hk : ¬a ∣ k) :
    ¬ flat (unitBit a) j k := by
  intro h
  obtain ⟨p,hp,pa,pj⟩ := missing ha hj
  obtain ⟨r,hr,ra,rk⟩ := missing ha hk
  by_cases ne : p=r
  · subst r
    have nz := at_double ha hp pa (j:=j*k) (by
      rw [← mul_assoc,hp.dvd_mul]
      exact not_or.mpr ⟨pj,rk⟩)
    have h1 := h.nat p (k*(a/p)) (j*(a/p))
    rw [← mul_assoc j k, ← mul_assoc k j, mul_comm k j, nz,
      zero_of_div hp pa (dvd_refl p)] at h1
    have bad : ∀ y : Bit, 1-y ≠ y-0 := by decide
    exact bad _ h1
  have h1 := h.nat (p*r) (a/p) (a/r)
  rw [at_corner ha hp pa hr ra ne (fun h => pj (dvd_mul_of_dvd_right h 2)) rk,
      zero_of_div hr ra (dvd_add (dvd_mul_left r p) (hit_others hr ra hp pa (Ne.symm ne) j)),
      zero_of_div hp pa (dvd_add (dvd_mul_right p r) (hit_others hp pa hr ra ne k)),
      zero_of_div hp pa (dvd_mul_right p r), sub_zero,sub_zero] at h1
  exact one_ne_zero h1

#print axioms mixed
end FirstPrimes.PeriodicFilter
