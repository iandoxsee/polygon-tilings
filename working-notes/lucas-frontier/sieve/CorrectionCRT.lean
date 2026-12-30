import GridRows

/-! Restricting the arithmetic correction to compatible CRT classes.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2] {N M A S L x y z : ℕ} {u : ℕ → ℕ → ℕ}

def Slice (N A z x : ℕ) := 0<x ∧ x<N ∧ N/A ∣ x ∧ x*z ≡ 1 [MOD A]

theorem sliceExists (hu : ValidInverse N u) (eq : N=A*S) (cop : A.Coprime S)
    (large : 1<A) (pos : 0<S) (cz : A.Coprime z) : ∃ x, Slice N A z x := by
  have hd : A ∣ N := eq.symm ▸ dvd_mul_right _ _
  obtain ⟨_,hv⟩ := hu z A hd large cz
  let b := Nat.chineseRemainder cop (u z A) 0
  have hi : b.val * z ≡ 1 [MOD A] :=
    (b.property.1.mul_right z).trans (by rwa [mul_comm])
  have h0 : 0 < b.val := by
    by_contra! h
    simp [Nat.ModEq,Nat.eq_zero_of_le_zero h,Nat.mod_eq_of_lt large] at hi
  have ha : 0 < A := by omega
  exact ⟨b.val,h0,by rw [eq]; exact Nat.chineseRemainder_lt_mul cop _ _ ha.ne' pos.ne',
    by rw [eq,Nat.mul_div_cancel_left _ ha]; exact Nat.modEq_zero_iff_dvd.mp b.property.2,hi⟩

theorem sliceCancel {B z' : ℕ} (sx : Slice N A z x) (sy : Slice N B z' y)
    (da : M ∣ A) (db : M ∣ B) (ez : z ≡ z' [MOD M]) : x ≡ y [MOD M] := by
  have h := sx.2.2.2.of_dvd da
  have h' := sy.2.2.2.of_dvd db
  have co : M.Coprime z := by
    have h1 := h.gcd_eq
    rw [Nat.gcd_one_left,Nat.gcd_comm] at h1
    exact (Nat.coprime_mul_iff_right.mp (show M.Coprime (x*z) from h1)).2
  exact Nat.ModEq.cancel_right_of_coprime co (h.trans (h'.symm.trans (ez.symm.mul_left y)))

lemma meetForward {f : ℕ → K} (hit : Meets N M f 0)
    (hx : 0<x) (hy : y<N) (eq : x ≡ y [MOD M]) (le : x≤y) : f x=f y := by
  have h := hit.jump hx (show x+(y-x)<N by omega) ((Nat.modEq_iff_dvd' le).mp eq)
  simpa only [Pi.zero_apply,add_zero,Nat.add_sub_of_le le] using h

theorem meetCongr {f : ℕ → K} (hit : Meets N M f 0) (hx : 0<x) (tx : x<N)
    (hy : 0<y) (ty : y<N) (eq : x ≡ y [MOD M]) : f x=f y := by
  rcases le_total x y with h|h
  · exact meetForward hit hx ty eq h
  · exact (meetForward hit hy tx eq.symm h).symm

def Good (N L : ℕ) := ∀ h, h ∣ N → (Squarefree (N/h) ↔ L ∣ h)

def localBit (K : Type*) [Field K] (L A z h : ℕ) :=
  if L ∣ h ∧ h ∣ A then W K h (z%h) else 0

omit [CharP K 2] in
theorem sliceEval (K : Type*) [Field K] (hu : ValidInverse N u) (sx : Slice N A z x)
    (good : Good N L) (hd : A ∣ N) :
    D K N u x = ∑ h ∈ N.divisors, localBit K L A z h := by
  unfold D localBit
  refine sum_congr rfl ?_
  intro h hh
  have dh := (Nat.mem_divisors.mp hh).1
  have ht := Nat.pos_of_mem_divisors hh
  by_cases big : 1<h
  · by_cases pass : L ∣ h ∧ h ∣ A
    · have hx := sx.2.2.2.of_dvd pass.2
      have hc : h.Coprime x := by
        have e := hx.gcd_eq
        rw [Nat.gcd_one_left,Nat.gcd_comm] at e
        exact (Nat.coprime_mul_iff_right.mp (show h.Coprime (x*z) from e)).1
      obtain ⟨small,iv⟩ := hu x h dh big hc
      have k := Nat.ModEq.cancel_left_of_coprime hc (iv.trans hx.symm)
      have e : u x h = z%h := by simpa [Nat.ModEq,Nat.mod_eq_of_lt small] using k
      rw [if_pos ⟨big,hc,(good h dh).mpr pass.1⟩,if_pos pass,e]
    · rw [if_neg pass]
      apply if_neg
      rintro ⟨_,co,sf⟩
      have c := co.of_dvd_right sx.2.2.1
      apply pass
      refine ⟨(good h dh).mp sf, c.dvd_of_dvd_mul_left ?_⟩
      rwa [Nat.div_mul_cancel hd]
  · have h1 : h=1 := by omega
    simp [h1,W,Nat.mod_one]

end FirstPrimes.Spacing
