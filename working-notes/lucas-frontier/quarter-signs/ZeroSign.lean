import RecursiveNorm
import ExceptionWindow

namespace Granville.ZeroSign

/-- Assemble a local halving obstruction without using a norm map.
    The single-coordinate observation kills global points and the
    allowed formal subgroup. The terminal detector is separate. -/
theorem noLift {G L V T : Type*} [AddCommGroup G] [AddCommGroup L]
    [AddCommGroup V] [AddCommGroup T]
    (loc : G →+ L) (formal : AddSubgroup L)
    (probe : L →+ V) (trace : L →+ T)
    (global : ∀ a, probe (loc a) = 0)
    (quiet : ∀ v ∈ formal, probe v = 0)
    (divide : ∀ a, loc a ∈ formal → ∃ y, y+y = a)
    (sync : ∀ u : L, u+u = 0 → probe u = 0 → ∃ b, loc b = u)
    (binary : ∀ x : T, x+x = 0)
    (w : L) (hw : w ∈ formal) (nonzero : trace w ≠ 0)
    (n : ℕ) (a : G) : loc a ≠ (2^n : ℕ) • w := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero,one_smul]
    intro h
    obtain ⟨b,hb⟩ := divide a (h.symm ▸ hw)
    apply nonzero
    rw [← h,← hb,map_add,map_add,binary]
  | succ n ih =>
    intro h
    have hm := formal.nsmul_mem hw (2^(n+1))
    obtain ⟨b,hb⟩ := divide a (h.symm ▸ hm)
    let v := (2^n : ℕ) • w
    have tors : loc b - v + (loc b - v) = 0 := by
      rw [sub_add_sub_comm,← map_add,hb,h,pow_succ',mul_smul,two_smul,sub_self]
    have seen : probe (loc b - v) = 0 := by
      rw [map_sub,global,quiet _ (formal.nsmul_mem hw _),sub_self]
    obtain ⟨c,hc⟩ := sync _ tors seen
    exact ih (b-c) (by rw [map_sub,hc,sub_sub_cancel])

/-- A list of probes separates torsion modulo the global subgroup.
    This does not require uniqueness of representatives for the columns. -/
theorem recover {G L V A : Type*} [AddCommGroup G] [AddCommGroup L]
    [AddCommGroup V] [AddCommGroup A]
    (loc : G →+ L) (probe : L →+ V) (cols : A →+ L)
    (global : ∀ x, probe (loc x) = 0)
    (cover : ∀ t : L, t+t=0 → ∃ (x : G) (v : A), t = loc x + cols v)
    (rank : ∀ v, probe (cols v) = 0 → v=0)
    (t : L) (tors : t+t=0) (eq : probe t=0) : ∃ x, loc x=t := by
  obtain ⟨x,v,h⟩ := cover t tors
  rw [h,map_add,global,zero_add] at eq
  exact ⟨x,by rw [h,rank v eq,map_zero,add_zero]⟩

/-- The one-coordinate torsion formula on the basis masks. -/
theorem first {B : Type*} [CommRing B] [CharP B 2]
    (r t b x y : B) :
    x*((r+b)+(t+b)) + y*(r+b) = x*(r+t)+y*(r+b) := by
  have two : (2:B)=0 := CharP.cast_eq_zero B 2
  linear_combination x*b*two

/-- Lag-one and lag-three collapse by Frobenius invariance of the trace. -/
theorem lag {B : Type*} [CommRing B] [CharP B 2] (tr : B →+ B)
    (sq : ∀ x, tr (x^2) = tr x) (x : B) :
    tr ((x+x^2)*(x^4+x^8)) = tr (x*(x^2+x^8)) := by
  have two : (2:B)=0 := CharP.cast_eq_zero B 2
  have c : tr (x*x^4) + tr (x*x^4) = 0 := by rw [← two_mul,two,zero_mul]
  have z : (x+x^2)*(x^4+x^8) =
      x*x^4 + x*x^8 + (x*x^2)^2 + (x*x^4)^2 := by ring
  rw [z,mul_add x (x^2) (x^8)]
  simp only [map_add,sq]
  linear_combination c

#print axioms noLift
#print axioms recover
#print axioms first
#print axioms lag
#check Granville.sharpTail
#print axioms Granville.sharpTail
end Granville.ZeroSign
