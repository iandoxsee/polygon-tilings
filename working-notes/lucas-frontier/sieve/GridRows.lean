import GridProjection
import ResidueGlue

/-! Projecting every adjacent comparison through a repeated prime.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2] {N p r M L k d a : ℕ}

def positions (N k : ℕ) := (Ico 1 (k+1)).filter (fun j => N.Coprime j)

omit [CharP K 2] in
theorem F_row (K : Type*) [Field K] (N k a : ℕ) :
    F K N k a = row K N (positions N k) a := by
  unfold F gridSum row positions
  rw [sum_filter,sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [entry, add_comm 1]

/-- Equality of the two vectors of paired rows. Both endpoints omit zero. -/
def Meets (N M : ℕ) (f g : ℕ → K) : Prop :=
  ∀ a, 0<a → a+M<N → f a+f (a+M) = g a+g (a+M)

theorem Meets.jump {f g : ℕ → K} (rows : Meets N M f g)
    (ha : 0<a) (hb : a+L<N) (hd : M ∣ L) :
    f a+g a = f (a+L)+g (a+L) := by
  obtain ⟨t,rfl⟩ := hd
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,← add_assoc] at hb ⊢
    have ht := rows (a+M*t) (by omega) hb
    refine (ih (by omega)).trans ?_
    apply CharTwo.add_eq_zero.mp
    rw [add_add_add_comm,ht,CharTwo.add_self_eq_zero]

theorem projectRows (ho : Odd N) (hp : p.Prime) (sq : p^2 ∣ N)
    (period : M ∣ p*L) {f : ℕ → K} (kill : ∀ a, f (p*a)=0)
    (rows : Meets N M (F K N k) f) :
    Meets (N/p) L (F K (N/p) (foldCut (N/p) k)) 0 := by
  intro a ha hb
  have hm : p*a+p*L < N := by
    rw [← Nat.mul_add]
    exact (Nat.mul_lt_mul_of_pos_left hb hp.pos).trans_le
      (by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
  have h := rows.jump (Nat.mul_pos hp.pos ha) hm period
  rw [← Nat.mul_add,kill,kill,add_zero,add_zero,projectF K ho sq, projectF K ho sq] at h
  simp only [Pi.zero_apply,add_zero]
  exact CharTwo.add_eq_zero.mpr h

theorem projectEither (ho : Odd N) (hp : p.Prime) (sq : p^2 ∣ N)
    (period : M ∣ p*L) {u : ℕ → ℕ → ℕ}
    (rows : Meets N M (F K N k) 0 ∨ Meets N M (F K N k) (D K N u)) :
    Meets (N/p) L (F K (N/p) (foldCut (N/p) k)) 0 := by
  rcases rows with zero|arithmetic
  · exact projectRows ho hp sq period (fun _ => rfl) zero
  · exact projectRows ho hp sq period (projectD K hp sq u) arithmetic

/-- The smaller modulus has its entire distinguished prime part removed.
Here Q is the power of that prime occurring at the top level. -/
def lowerPeriod (N p Q : ℕ) := (N/p) / (N/p).gcd Q

theorem compatiblePeriod {Q : ℕ} (hN : N = M*Q) (cop : M.Coprime Q)
    (hp : p ∣ N) : M ∣ p * lowerPeriod N p Q := by
  let c := (N/p).gcd Q
  have hc : M.Coprime c := cop.of_dvd_right (Nat.gcd_dvd_right _ _)
  have hf : lowerPeriod N p Q * c = N/p := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  apply hc.dvd_of_dvd_mul_right
  rw [mul_assoc,hf,Nat.mul_div_cancel' hp,hN]
  exact dvd_mul_right _ _

/-- An arbitrary prefix which meets the zero target must be an extreme. -/
def ExtremeOnly (K : Type*) [Field K] (d L : ℕ) : Prop :=
  ∀ k, 2*k < d → Meets d L (F K d k) 0 → k=0 ∨ k=d/2

theorem foldedNear (ho : Odd d) (h : foldCut d k = 0 ∨ foldCut d k = d/2) :
    NearZero (2*(k:ℤ)+1) d := by
  have hm := Nat.mod_lt k ho.pos
  have od := Nat.odd_iff.mp ho
  unfold foldCut at h
  have hs : k%d=0 ∨ k%d=d-1 ∨ k%d=d/2 := by omega
  have ht : (k:ℤ) = ↑(k%d)+(d:ℤ)*(↑(k/d)) := by
    exact_mod_cast (Nat.mod_add_div k d).symm
  rcases hs with h0|h1|h2
  · refine ⟨1,by decide,by decide,2*↑(k/d),?_⟩
    rw [ht,h0,Nat.cast_zero]
    ring
  · have he : (↑(k%d):ℤ) = d-1 := by omega
    refine ⟨-1,by decide,by decide,2*↑(k/d)+2,?_⟩
    rw [ht,he]
    ring
  · have he : 2*(↑(k%d):ℤ)+1 = d := by omega
    refine ⟨0,by decide,by decide,2*↑(k/d)+1,?_⟩
    rw [ht]
    rw [show 2*((↑(k%d):ℤ)+d*↑(k/d))+1-0 = 2*↑(k%d)+1 + (d:ℤ)*(2*↑(k/d)) by ring, he]
    ring

theorem nearExtreme (ho : Odd N) (hk : 2*k < N)
    (near : NearZero (2*(k:ℤ)+1) N) : k=0 ∨ k=N/2 := by
  obtain ⟨i,hm,hp,hd⟩ := near
  have od := Nat.odd_iff.mp ho
  have hc := ho.pos
  by_cases h : 2*(k:ℤ)+1-i < N
  · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  have hj : (N:ℤ) ∣ 2*(k:ℤ)+1-i-N := dvd_sub hd (dvd_refl _)
  by_cases h1 : N=1
  · omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hj (by omega)
  omega

end FirstPrimes.Spacing
