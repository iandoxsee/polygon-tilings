import Small32
import Cases32

namespace Granville.Real32
open Audit28 Rigidity29 LayerPrimitive ExceptionAudit
set_option maxHeartbeats 1500000
variable {P Q : ℤ} {n m : ℕ}

lemma useBox {r s : ℕ} (hb : box n r s) (p : P.natAbs ≤ r) (q : Q.natAbs ≤ s) :
    cert P Q n = true := by
  have h := hb ⟨(P+r).toNat, by omega⟩ ⟨(Q+s).toNat,by omega⟩
  dsimp at h
  rwa [show ((P+r).toNat:ℤ)-r=P by omega,show ((Q+s).toNat:ℤ)-s=Q by omega] at h

lemma getCert {y : ℕ} (hn : 30<n) (cap : n<256)
    (low : 2 ≤ y) (cost : y^(n.totient/2-4) ≤ 64*n)
    (yp : P.natAbs^2 ≤ 4*y) (yq : Q.natAbs ≤ y) :
    cert P Q n = true := by
  have e := (Nat.pow_le_pow_left low _).trans cost
  obtain ⟨a,b⟩ := degreeTest ⟨n,cap⟩ hn e
  change n ≤ 120 at a
  by_cases z : y < 8
  · apply useBox (smallBox ⟨n,by omega⟩ hn e) _ (by omega)
    nlinarith
  have f : n=36 ∨ n=42 := b ((Nat.pow_le_pow_left (by omega : 8 ≤ y) _).trans cost)
  have d : 2 ≤ n.totient/2-4 := by have := phiTwelve hn; omega
  have l := (Nat.pow_le_pow_right (show 0<y by omega) d).trans cost
  have yb : y ≤ 51 := by nlinarith [show n≤42 by omega]
  have hb : box n 14 51 := by
    rcases f with rfl|rfl
    · exact largeBox.1
    · exact largeBox.2
  apply useBox hb _ (by omega)
  nlinarith

theorem everyReal (hp : Admissible P Q) (hn : 30<n) (real : 4*Q<P^2)
    (sq : payload P Q n=m^2) :
    64 * B P Q^4 < (payload P Q n:ℝ) := by
  by_contra! sm
  have cap := (tiny hp hn real sm).1
  let y := (yy P Q).toNat
  let b := max (P.natAbs^2) (4*Q.natAbs)
  have cast : (y:ℝ)=scale P Q := by
    have l : 0 ≤ yy P Q := by
      unfold yy
      split <;> nlinarith [abs_nonneg Q]
    unfold y
    rw [← Int.cast_natCast,Int.toNat_of_nonneg l]
    unfold yy scale
    split <;> push_cast <;> ring
  have bc : (b:ℝ)=4*B P Q := by
    unfold b B
    rw [Nat.cast_max, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,sq_abs,
      mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤4)]
    congr 1
    ring
  obtain ⟨a,bb⟩ := scale_bounds hp real
  rw [← cast] at a bb
  have low : 2 ≤ y := by exact_mod_cast a
  have ub : b ≤ 4*y := by
    exact_mod_cast (show (b:ℝ) ≤ 4*y by rw [bc]; linarith)
  have b4 : 4*payload P Q n ≤ b^4 := by
    exact_mod_cast (show 4*(payload P Q n:ℝ) ≤ (b:ℝ)^4 by rw [bc]; linarith)
  have he : n.totient = 2*(n.totient/2) := by
    obtain ⟨d,hd⟩ := Nat.totient_even (by omega : 2<n)
    omega
  have top : y^(n.totient/2) ≤ last P Q n := by
    have l := real_layer hp hn real
    rw [← cast,he,mul_comm 2,pow_mul] at l
    exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by decide : 2≠0)).mp l
  have rel : 4*y^(n.totient/2) ≤ n*b^4 := by
    have g := Nat.le_of_dvd (show 0<n by omega) (Nat.gcd_dvd_left n (last P Q n))
    have z : last P Q n ≤ n * payload P Q n :=
      le_trans (Audit27.split n (last P Q n)).le (Nat.mul_le_mul_right _ g)
    exact (Nat.mul_le_mul_left 4 (top.trans z)).trans (by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left _ b4)
  have cost : y^(n.totient/2-4) ≤ 64*n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<4*y^4 by have : 0<y := (by omega); positivity)
    have d : 4 ≤ n.totient/2 := by have := phiTwelve hn; omega
    rw [← mul_assoc,mul_comm _ 4,mul_assoc,← pow_add,Nat.sub_add_cancel d]
    refine rel.trans ((Nat.mul_le_mul_left n (Nat.pow_le_pow_left ub 4)).trans ?_)
    exact le_of_eq (by ring)
  have ok := getCert hn cap low cost
    (le_trans (le_max_left (P.natAbs^2) (4*Q.natAbs)) ub)
    (show Q.natAbs ≤ y from by
      have := le_trans (le_max_right (P.natAbs^2) (4*Q.natAbs)) ub
      omega)
  have co := Int.isCoprime_iff_nat_coprime.mp hp.2.2.1
  unfold cert at ok
  rw [if_pos ⟨hp.1,hp.2.1,real,co⟩] at ok
  dsimp only at ok
  rw [if_pos rel,decide_eq_true_eq] at ok
  rcases ok with h|h
  · exact (not_lt_of_ge b4) h
  · exact h (by rw [sq,Nat.sqrt_eq'])

theorem recoverEveryReal (hp : Admissible P Q) (hn : 30<n) (real : 4*Q<P^2)
    (sq : payload P Q n=m^2) (R S : ℤ) (bd : B R S ≤ B P Q)
    (dv : m ∣ (S*P^2-Q*R^2).natAbs) : S*P^2=Q*R^2 :=
  half_unique hp sq (everyReal hp hn real sq) bd dv

#print axioms recoverEveryReal
#print axioms everyReal
end Granville.Real32
