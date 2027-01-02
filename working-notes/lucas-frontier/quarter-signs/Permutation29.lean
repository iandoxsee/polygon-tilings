import Lift28
import Admissible27

namespace Granville.Permutation29
open LayerPrimitive Audit27 Audit28 ExceptionAudit

variable {P Q X Y W : ℤ} {n t p : ℕ}

lemma pos (hp : Admissible P Q) (hn : 12<n) (h : t ∣ payload P Q n) : 0<t :=
  Nat.pos_of_dvd_of_pos (dvd_trans h (payload_div (by omega)))
    (Int.natAbs_pos.mpr (hp.2.2.2.2 _ (by omega)))

lemma prime_data (hp : Admissible P Q) (hn : 12<n) (pr : LayerPrimitive.Prime p)
    (hit : p ∣ payload P Q n) :
    ¬ p ∣ n ∧ ¬(p:ℤ) ∣ P ∧ ¬(p:ℤ) ∣ P^2-4*Q ∧
    ∀ j, (p:ℤ) ∣ U P Q j ↔ n ∣ j := by
  have n0 : 0<n := by omega
  obtain ⟨A,C,la,e⟩ := actual P Q n0 (hp.2.2.2.2 n n0)
  have off := clean_off hp hn la pr (by rw [e]; exact hit)
  have law := (prime_profile hp hn pr hit).2.1
  exact ⟨off,off_P hp hn pr hit,LucasDiscriminant.away pr (admissibleCp hp) n0 off
    ((law _).mpr (dvd_refl _)),law⟩

lemma first_coprime (hp : Admissible P Q) (hn : 12<n) (h : t ∣ payload P Q n) :
    IsCoprime (t:ℤ) P := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  exact Nat.coprime_of_dvd fun p pr d =>
    mt cast_dvd.mp (off_P hp hn (Nat.prime_def.mp pr) (dvd_trans d h))

/-- On the entire coefficient class through Q, including nonadmissible
points, each primitive prime sees precisely the coefficient distance. -/
theorem distance_prime (hp : Admissible P Q) (hn : 12<n) (pr : LayerPrimitive.Prime p)
    (hit : p ∣ payload P Q n) (x : (p:ℤ) ∣ X-Q) (y : (p:ℤ) ∣ Y-Q) (k : ℕ) :
    (p:ℤ)^k ∣ U P Y n - U P X n ↔ (p:ℤ)^k ∣ Y-X := by
  have sm : (p:ℤ) ∣ Y-X := by simpa using dvd_sub y x
  refine ⟨?_, fun h => ?_⟩
  swap
  · rw [← Nat.cast_pow] at h ⊢
    exact congr_Q P X Y h n
  obtain ⟨off,np,_,law⟩ := prime_data hp hn pr hit
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  intro d
  obtain ⟨E,e⟩ := taylor_Q P X (Y-X) j
  rw [add_sub_cancel, mul_comm (Y-X)] at e
  have high := dvd_mul_of_dvd_right d (P^2-4*X)
  rw [e] at high
  refine (cancel_int pr ?_ k).mp high
  intro bad
  have z : (p:ℤ) ∣ U P X (j+1) := by
    simpa using dvd_add (congr_Q P Q X x (j+1)) ((law _).mpr (dvd_refl _))
  have b := dvd_sub bad (dvd_mul_of_dvd_left sm E)
  rw [add_sub_cancel_right] at b
  have v := dvd_add b (dvd_mul_of_dvd_right z (2*j))
  rw [sub_add_cancel] at v
  have prev : ¬ (p:ℤ) ∣ U P X j := by
    intro r
    have a : (p:ℤ) ∣ U P Q j := by simpa using dvd_sub r (congr_Q P Q X x j)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((law j).mp a)
  have w := (pr.zsplit ((pr.zsplit v).resolve_right prev)).resolve_right np
  apply off
  exact_mod_cast w

theorem distance (hp : Admissible P Q) (hn : 12<n) (h : t ∣ payload P Q n)
    (x : (t:ℤ) ∣ X-Q) (y : (t:ℤ) ∣ Y-Q) (k : ℕ) :
    (t:ℤ)^k ∣ U P Y n - U P X n ↔ (t:ℤ)^k ∣ Y-X := by
  refine ⟨fun d => ?_, fun d => ?_⟩
  · rw [← intpow,Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p i pr hi
    by_cases e : i = 0
    · simp [e]
    have pt := pr.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ e) hi)
    have a : (p:ℤ) ∣ (t:ℤ) := by exact_mod_cast pt
    rw [intpow]
    apply (distance_prime hp hn (Nat.prime_def.mp pr) (dvd_trans pt h)
      (dvd_trans a x) (dvd_trans a y) i).mp
    exact dvd_trans (by exact_mod_cast hi : (p:ℤ)^i ∣ (t:ℤ)^k) d
  · rw [← Nat.cast_pow] at d ⊢
    exact congr_Q P X Y d n

def line (Q W : ℤ) (t : ℕ) (x : ℤ) : ℤ := Q + t*W*x
def digit (P Q W : ℤ) (n t : ℕ) (x : ℤ) := U P (line Q W t x) n / (t:ℤ)

lemma line_mem (Q W : ℤ) (t : ℕ) (x : ℤ) : (t:ℤ) ∣ line Q W t x - Q := by
  unfold line
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma digit_eq (h : t ∣ payload P Q n) (hn : 12<n) (W x : ℤ) :
    (t:ℤ)*digit P Q W n t x = U P (line Q W t x) n := by
  apply Int.mul_ediv_cancel'
  have u := cast_dvd.mp (dvd_trans h (payload_div (by omega : 0<n)))
  simpa using dvd_add (congr_Q P Q _ (line_mem Q W t x) n) u

theorem precision (hp : Admissible P Q) (hn : 12<n) (h : t ∣ payload P Q n)
    (w : IsCoprime (t:ℤ) W) (k : ℕ) (x y : ℤ) :
    (t:ℤ)^k ∣ digit P Q W n t y - digit P Q W n t x ↔ (t:ℤ)^k ∣ y-x := by
  have nz : (t:ℤ) ≠ 0 := by exact_mod_cast (pos hp hn h).ne'
  have eq := distance hp hn h (line_mem Q W t x) (line_mem Q W t y) (k+1)
  rw [pow_succ',← digit_eq h hn,← digit_eq h hn,← mul_sub,
    show line Q W t y - line Q W t x = t*(W*(y-x)) by unfold line; ring,
    mul_dvd_mul_iff_left nz,mul_dvd_mul_iff_left nz] at eq
  exact eq.trans ⟨w.pow_left.dvd_of_dvd_mul_left,fun d => dvd_mul_of_dvd_right d _⟩

def mapAt (P Q W : ℤ) (n t k : ℕ) (x : ZMod (t^k)) : ZMod (t^k) :=
  ↑(digit P Q W n t x.cast)

/-- All lift depths and all products of primitive prime powers at once. -/
theorem permutation (hp : Admissible P Q) (hn : 12<n) (h : t ∣ payload P Q n)
    (w : IsCoprime (t:ℤ) W) (k : ℕ) :
    Function.Bijective (mapAt P Q W n t k) := by
  have : NeZero (t^k) := ⟨(Nat.pow_pos (pos hp hn h)).ne'⟩
  suffices inj : Function.Injective (mapAt P Q W n t k) from
    ⟨inj,Finite.surjective_of_injective inj⟩
  intro x y e
  unfold mapAt at e
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow, precision hp hn h w] at e
  rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_zmod_cast,ZMod.intCast_zmod_cast] at e
  exact e

#print axioms permutation
end Granville.Permutation29
