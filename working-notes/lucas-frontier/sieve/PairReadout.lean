import PairStair

/-! Recover the coefficients of a mixture of ordinary inverse targets
using two columns of the CRT table. -/
namespace FirstPrimes.PairSpan
open Finset
variable {p s : ℕ}

theorem two_columns (hp : 2<p) (lt : p+2≤s) (co : p.Coprime s) :
    ∃ y b, Allowed s p 0 y ∧ Allowed s p 0 b ∧
      ∀ i<p, stepBit p s i y + stepBit p s i b =
        if i=p-1 then 1 else 0 := by
  have active : Allowed p s 0 (p-1) := by
    refine ⟨by omega,fun h => ?_⟩
    have d := co.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp h)
    have := Nat.le_of_dvd (by omega : 0<p-1) d
    omega
  obtain ⟨y,hy,h⟩ := pivot hp lt co (.inl rfl) active (by omega)
  obtain ⟨b,hb,e⟩ := baseline hp lt (show Shifts p s 0 from .inl rfl)
  refine ⟨y,b,hy,hb,fun i hi => ?_⟩
  rw [e i hi,add_zero,h]
  split_ifs <;> first | omega | rfl

def mix (I : Finset ℕ) (L : ℕ → Bit) (T : ℕ → ℕ → ℕ → Bit) (i y : ℕ) :=
  ∑ h ∈ I, L h * T h i y

/-- T h is the h-th possible target matrix. In row i its first coordinate
is x h i. The distinguished row i=h has first coordinate p-1. -/
theorem readout (hp : 2<p) (lt : p+2≤s) (co : p.Coprime s)
    (I : Finset ℕ) (even : Even I.card)
    (r : ℕ → ℕ → Bit) (x : ℕ → ℕ → ℕ) (d : ℕ → Bit)
    (labels : ∀ h ∈ I, ∀ i ∈ I, x h i < p ∧ (x h i=p-1 ↔ i=h)) :
    let T := fun h i y => (r h i:Bit)+d y+stepBit p s (x h i) y
    ∃ y b, Allowed s p 0 y ∧ Allowed s p 0 b ∧
      ∀ L : ℕ → Bit, let v := fun i => mix I L T i y + mix I L T i b
                      ∀ i ∈ I, L i = v i + (d y + d b) * (∑ j ∈ I, v j) := by
  intro T
  obtain ⟨y,b,hy,hb,e⟩ := two_columns hp lt co
  refine ⟨y,b,hy,hb,?_⟩
  intro L v
  have pair (h : ℕ) (hh : h ∈ I) (i : ℕ) (hi : i ∈ I) :
      T h i y + T h i b = d y + d b + if i=h then 1 else 0 := by
    obtain ⟨le,eq⟩ := labels h hh i hi
    have hstep := e _ le
    simp only [eq] at hstep
    rw [← hstep]
    unfold T
    linear_combination twice (r h i:Bit)
  have form (i : ℕ) (hi : i ∈ I) :
      v i = (d y + d b)*(∑ h ∈ I, L h) + L i := by
    unfold v mix
    rw [← sum_add_distrib]
    have e1 : L i = ∑ h ∈ I, if i=h then L h else 0 := by rw [sum_ite_eq,if_pos hi]
    conv_rhs => rhs; rw [e1]
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro h hh
    rw [← mul_add,pair h hh i hi]
    by_cases eq : i=h
    · subst i; simp; ring
    · simp [eq,mul_comm]
  have sumv : (∑ j ∈ I, v j) = ∑ h ∈ I, L h := by
    have z : (I.card:Bit)=0 := by
      rw [← ZMod.natCast_mod _ 2,Nat.even_iff.mp even,Nat.cast_zero]
    rw [sum_congr rfl form,sum_add_distrib,sum_const,nsmul_eq_mul,z,zero_mul,zero_add]
  intro i hi
  rw [sumv,form i hi,add_comm _ (L i),add_assoc,twice,add_zero]

#print axioms readout
end FirstPrimes.PairSpan
