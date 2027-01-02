import Lift28
import LucasArch27
import PhiTwelve

noncomputable section
namespace Granville.Rigidity29
open LayerPrimitive Audit27 Audit28 OldBound ExceptionAudit Polynomial Finset
open scoped ComplexConjugate
variable {P Q R S : ℤ} {n : ℕ} {a b ζ : ℂ}
set_option maxHeartbeats 1000000


lemma root_unit (hn : 0<n) (h : ζ ∈ nthRootsFinset n (1:ℂ)) : ‖ζ‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg ζ) zero_le_one hn.ne').mp
  rw [← norm_pow,(Polynomial.mem_nthRootsFinset hn _).mp h]
  simp

lemma full_product (hn : 0<n) (h : IsPrimitiveRoot ζ n) :
    ∏ η ∈ (nthRootsFinset n (1:ℂ)).erase ζ, ‖ζ-η‖ = (n:ℝ) := by
  have mem : ζ ∈ (X^n-C (1:ℂ)).roots :=
    (Polynomial.mem_nthRoots hn).mpr h.pow_eq_one
  have ev := (IsAlgClosed.splits _).eval_root_derivative
    (monic_X_pow_sub_C _ hn.ne') mem
  rw [← norm_prod]
  have eq : (∏ η ∈ (nthRootsFinset n (1:ℂ)).erase ζ, (ζ-η)) =
      (((X^n-C (1:ℂ)).roots.erase ζ).map (ζ - ·)).prod := by
    change (((nthRoots n (1:ℂ)).dedup.erase ζ).map (ζ - ·)).prod = _
    rw [Multiset.dedup_eq_self.mpr h.nthRoots_one_nodup]
    rfl
  rw [eq,← ev,derivative_sub,derivative_C,sub_zero,derivative_X_pow,eval_mul,
      eval_X_pow,eval_C,norm_mul,Complex.norm_natCast,norm_pow,
      h.norm'_eq_one hn.ne',one_pow,mul_one]

def traceRoot (ζ : ℂ) : ℝ := 2+2*ζ.re

lemma trace_identity (hs : (P:ℂ)=a+b) (hq : (Q:ℂ)=a*b) (hz : ‖ζ‖=1) :
    |(P:ℝ)^2-traceRoot ζ * (Q:ℝ)| = ‖a-ζ*b‖ * ‖a-conj ζ*b‖ := by
  have prod : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz];simp
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul]
  congr 1
  simp only [traceRoot,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_intCast,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat,hs,hq]
  have sum := Complex.add_conj ζ
  push_cast at sum
  linear_combination a*b*sum - b^2*prod

lemma compare_roots {η : ℂ} (hz : ‖ζ‖ = 1) (he : ‖η‖ = 1)
    (close : ‖a-ζ*b‖ ≤ ‖a-η*b‖) :
    ‖ζ-η‖ * max ‖a‖ ‖b‖ ≤ 2*‖a-η*b‖ := by
  rcases le_total ‖a‖ ‖b‖ with h|h
  · rw [max_eq_right h,← norm_mul, show (ζ-η)*b = (a-η*b)-(a-ζ*b) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [max_eq_left h,← norm_mul,show (ζ-η)*a = ζ*(a-η*b)-η*(a-ζ*b) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,hz,he]
  linarith

lemma primitive_product (hn : 0<n) (h : ζ ∈ primitiveRoots n ℂ) :
    (n:ℝ) ≤ (∏ η ∈ (primitiveRoots n ℂ).erase ζ, ‖ζ-η‖)*2^(n-n.totient) := by
  let All := nthRootsFinset n (1:ℂ)
  let Pr := primitiveRoots n ℂ
  have hz := (mem_primitiveRoots hn).mp h
  have sub : Pr.erase ζ ⊆ All.erase ζ := by
    intro η hh
    obtain ⟨ne,e⟩ := mem_erase.mp hh
    exact mem_erase.mpr ⟨ne,((mem_primitiveRoots hn).mp e).mem_nthRootsFinset hn⟩
  rw [← full_product hn hz,← prod_sdiff sub,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => norm_nonneg _))
  have card : ((All.erase ζ) \ (Pr.erase ζ)).card = n-n.totient := by
    rw [card_sdiff_of_subset sub, card_erase_of_mem (hz.mem_nthRootsFinset hn),
      card_erase_of_mem h,hz.card_nthRootsFinset,Complex.card_primitiveRoots]
    have := Nat.totient_pos.mpr hn
    omega
  rw [← card,← prod_const]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro η he
  have e := root_unit hn (mem_erase.mp (mem_sdiff.mp he).1).2
  apply (norm_sub_le _ _).trans
  rw [hz.norm'_eq_one hn.ne',e];norm_num


lemma arch_estimate (hn : 30<n) (h : ζ ∈ primitiveRoots n ℂ)
    (best : ∀ η ∈ primitiveRoots n ℂ, ‖a-ζ*b‖ ≤ ‖a-η*b‖)
    (hs : (P:ℂ)=a+b) (hq : (Q:ℂ)=a*b) :
    |(P:ℝ)^2-traceRoot ζ * (Q:ℝ)| * (max ‖a‖ ‖b‖)^(n.totient-2)*(n:ℝ)
      ≤ 2^n*‖piece a b n‖ := by
  have pos : 0<n := by omega
  have ph := phiTwelve hn
  have hz := ((mem_primitiveRoots pos).mp h).norm'_eq_one pos.ne'
  let H := max ‖a‖ ‖b‖
  let A := (primitiveRoots n ℂ).erase ζ
  have ha : ‖a‖ ≤ H := le_max_left _ _
  have hb : ‖b‖ ≤ H := le_max_right _ _
  have h0 : 0 ≤ H := (norm_nonneg _).trans ha
  have c : ‖a-conj ζ*b‖ ≤ 2*H := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul, Complex.norm_conj,hz]
    linarith
  have sz : A.card = n.totient-1 := by
    unfold A
    rw [card_erase_of_mem h,Complex.card_primitiveRoots]
  have comp : (∏ η ∈ A, ‖ζ-η‖) * H^(n.totient-1) ≤
      2^(n.totient-1) * ∏ η ∈ A, ‖a-η*b‖ := by
    rw [← sz,← prod_const,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) h0)
    intro η e
    have m := (mem_erase.mp e).2
    exact compare_roots hz (((mem_primitiveRoots pos).mp m).norm'_eq_one pos.ne') (best η m)
  rw [trace_identity hs hq hz]
  calc
    _ ≤ ‖a-ζ*b‖*(2*H)*H^(n.totient-2)*((∏ η ∈ A, ‖ζ-η‖)*2^(n-n.totient)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (norm_nonneg _))
        (by positivity)) (primitive_product pos h) (by positivity) (by positivity)
    _ = (2*2^(n-n.totient)*‖a-ζ*b‖)*((∏ η ∈ A, ‖ζ-η‖)*H^(n.totient-1)) := by
      rw [show n.totient-1 = (n.totient-2)+1 by omega,pow_succ];ring
    _ ≤ (2*2^(n-n.totient)*‖a-ζ*b‖) * (2^(n.totient-1)*∏ η ∈ A, ‖a-η*b‖) :=
      mul_le_mul_of_nonneg_left comp (by positivity)
    _ = _ := by
      have e : (2:ℝ)^n = 2*2^(n-n.totient)*2^(n.totient-1) := by
        have := Nat.totient_le n
        conv_rhs => lhs; lhs; rw [← pow_one (2:ℝ)]
        rw [←pow_add,←pow_add,show 1+(n-n.totient)+(n.totient-1) = n by omega]
      rw [e,piece,norm_prod,← mul_prod_erase _ _ h]
      unfold A
      ring


def B (P Q : ℤ) : ℝ := max ((P:ℝ)^2/4) |(Q:ℝ)|
def depth (n : ℕ) : ℕ := (n.totient - 2)/2

lemma depth_ge (hn : 30<n) : 5 ≤ depth n := by
  have h := phiTwelve hn
  unfold depth
  omega

lemma B_ge (hp : Admissible P Q) : 1 ≤ B P Q := by
  apply le_max_of_le_right
  have : 1 ≤ Q.natAbs := Int.natAbs_pos.mpr hp.2.1
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast this

lemma B_le (hs : (P:ℂ)=a+b) (hq : (Q:ℂ)=a*b) :
    B P Q ≤ (max ‖a‖ ‖b‖)^2 := by
  have h : ‖a‖ ≤ max ‖a‖ ‖b‖ := le_max_left _ _
  have g : ‖b‖ ≤ max ‖a‖ ‖b‖ := le_max_right _ _
  apply max_le
  · have p : |(P:ℝ)| ≤ 2 * max ‖a‖ ‖b‖ := by
      rw [← Complex.norm_intCast,hs,two_mul]
      exact (norm_add_le _ _).trans (add_le_add h g)
    have e := pow_le_pow_left₀ (abs_nonneg _) p 2
    rw [sq_abs] at e
    linarith
  rw [← Complex.norm_intCast,hq,norm_mul,sq]
  exact mul_le_mul h g (norm_nonneg _) ((norm_nonneg _).trans h)

def Close (P Q : ℤ) (n : ℕ) (ζ : ℂ) : Prop :=
  ζ ∈ primitiveRoots n ℂ ∧
  |(P:ℝ)^2-traceRoot ζ * (Q:ℝ)| * B P Q ^ depth n ≤ 2^n*(payload P Q n : ℝ)

/-- A root chosen from the primitive roots gives a sharp uniform bound
    on the error in the coefficient ratio. No reality hypothesis on the Lucas roots. -/
theorem close_exists (hp : Admissible P Q) (hn : 30<n) : ∃ ζ : ℂ, Close P Q n ζ := by
  have pos : 0<n := by omega
  obtain ⟨a,b,_,hs,hq,_⟩ := RationalTriple.arch hp hn
  have ex : (primitiveRoots n ℂ).Nonempty :=
    card_pos.mp (by rw [Complex.card_primitiveRoots];exact Nat.totient_pos.mpr pos)
  obtain ⟨ζ,h,best⟩ := exists_min_image (primitiveRoots n ℂ) (fun z => ‖a-z*b‖) ex
  refine ⟨ζ,h,?_⟩
  have e := arch_estimate hn h best hs hq
  rw [← exact_piece hp (by omega) a b hs hq] at e
  have hpw : B P Q ^ depth n ≤ (max ‖a‖ ‖b‖)^(n.totient-2) := by
    have g := B_ge hp
    have m := pow_le_pow_left₀ (show 0 ≤ B P Q by linarith) (B_le hs hq) (depth n)
    obtain ⟨l,hl⟩ := Nat.totient_even (by omega : 2<n)
    rwa [← pow_mul,show 2*depth n=n.totient-2 by unfold depth;omega] at m
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr pos : (0:ℝ)<n)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw (abs_nonneg _))
      (Nat.cast_nonneg n)).trans (e.trans ?_)
  have g := Nat.le_of_dvd pos (Nat.gcd_dvd_left n (last P Q n))
  rw [mul_right_comm _ (payload P Q n:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  exact le_trans (Audit27.split n (last P Q n)).le (Nat.mul_le_mul_right _ g)


lemma payload_positive (hp : Admissible P Q) (hn : 30<n) :
    0 < payload P Q n :=
  Nat.pos_of_dvd_of_pos (payload_div (by omega))
    (Int.natAbs_pos.mpr (hp.2.2.2.2 n (by omega)))

def Label (P Q R S : ℤ) (T : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ T → (p:ℤ) ∣ S*P^2-Q*R^2

/-- Shared labels at every prime of a common divisor force equality of
    the two normalized ratios modulo that divisor, to its full depth. -/
theorem deep_lift {T : ℕ} (hp : Admissible P Q) (hr : Admissible R S)
    (hn : 30<n) (l : T ∣ payload P Q n) (r : T ∣ payload R S n)
    (lab : Label P Q R S T) :
    T ∣ (S*P^2-Q*R^2).natAbs := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k pr pk
  by_cases kz : k=0
  · simp [kz]
  have pt := dvd_trans (dvd_pow_self p kz) pk
  have a := dvd_trans pk (dvd_trans l (payload_div (by omega)))
  have b := dvd_trans pk (dvd_trans r (payload_div (by omega)))
  rw [intpow]
  exact unique_lift hp hr (by omega : 12<n) (Nat.prime_def.mp pr) (dvd_trans pt l)
    (lab p pr pt) (intpow.mp a) (intpow.mp b)

lemma lower_det {T : ℕ} (ne : S*P^2 ≠ Q*R^2)
    (dv : T ∣ (S*P^2-Q*R^2).natAbs) :
    (T:ℝ) ≤ |(S:ℝ)*(P:ℝ)^2-(Q:ℝ)*(R:ℝ)^2| := by
  have e : (T:ℝ) ≤ ((S*P^2-Q*R^2).natAbs:ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) dv)
  rw [Nat.cast_natAbs,Int.cast_abs] at e
  push_cast at e
  exact e

lemma upper_det (hp : Admissible P Q) (hr : Admissible R S)
    (left : Close P Q n ζ) (right : Close R S n ζ) (order : B P Q ≤ B R S) :
    |(S:ℝ)*(P:ℝ)^2-(Q:ℝ)*(R:ℝ)^2| * B P Q ^ depth n ≤
      2^n*((payload P Q n:ℝ)+(payload R S n:ℝ))*B R S := by
  have non : 0≤B P Q := le_trans zero_le_one (B_ge hp)
  have pos : 0≤B R S := le_trans zero_le_one (B_ge hr)
  have a : |(Q:ℝ)| ≤ B R S := (le_max_right _ _).trans order
  have b : |(S:ℝ)| ≤ B R S := le_max_right _ _
  have x := left.2
  have y := right.2
  let u := (P:ℝ)^2-traceRoot ζ*(Q:ℝ)
  let v := (R:ℝ)^2-traceRoot ζ*(S:ℝ)
  have s : |u| * B P Q^depth n ≤ 2^n*(payload P Q n:ℝ) := x
  have t : |v| * B P Q^depth n ≤ 2^n*(payload R S n:ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ non order _) (abs_nonneg _)).trans y
  rw [show (S:ℝ)*(P:ℝ)^2-Q*(R:ℝ)^2 = u*S-v*Q by unfold u v;ring]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_right_comm |u|,mul_right_comm |v|,mul_add (2^n : ℝ),add_mul]
  exact add_le_add (mul_le_mul s b (abs_nonneg _) (by positivity))
    (mul_le_mul t a (abs_nonneg _) (by positivity))

/-- Gap between distinct solutions on a common full lift and real branch. -/
theorem branch_gap (hp : Admissible P Q) (hr : Admissible R S) (hn : 30<n)
    (left : Close P Q n ζ) (right : Close R S n ζ)
    (same : payload P Q n = payload R S n) (lab : Label P Q R S (payload P Q n))
    (ne : S*P^2 ≠ Q*R^2) (order : B P Q ≤ B R S) :
    B P Q ^ depth n ≤ 2^(n+1) * B R S := by
  have lo := lower_det ne (deep_lift hp hr hn (dvd_refl _) (dvd_of_eq same) lab)
  have hi := upper_det hp hr left right order
  have pos : 0≤ B P Q := le_trans zero_le_one (B_ge hp)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (payload_positive hp hn) :
    (0:ℝ)<payload P Q n)
  refine (mul_le_mul_of_nonneg_right lo (by positivity)).trans (hi.trans ?_)
  rw [same,pow_succ]
  exact le_of_eq (by ring)

#print axioms close_exists
#print axioms branch_gap


lemma primeQ (hp : Admissible P Q) (hn : 30<n) :
    IsCoprime (payload P Q n : ℤ) Q := by
  have pos : 0<n := by omega
  have cop (j : ℕ) : IsCoprime (U P Q (j+1)) Q := by
    induction j with
    | zero => exact ⟨1,0,by simp [U]⟩
    | succ j ih =>
      rw [recU,IsCoprime.sub_mul_left_left_iff]
      exact hp.2.2.1.mul_left ih
  have u : IsCoprime (U P Q n) Q := by
    obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [e];exact cop j
  exact u.of_isCoprime_of_dvd_left (cast_dvd.mp (payload_div pos))

theorem coefficient_lift (hp : Admissible P Q) (hn : 30<n) :
    ∃ α k : ℤ, P^2 = α*Q + payload P Q n * k ∧ IsCoprime k Q := by
  obtain ⟨u,v,e⟩ := primeQ hp hn
  refine ⟨v*P^2,u*P^2,?_,?_⟩
  · linear_combination -P^2*e
  have h : IsCoprime (P^2) Q := hp.2.2.1.pow_left
  have g : IsCoprime (P^2-v*P^2*Q) Q := by
    rw [mul_comm (v*P^2) Q,IsCoprime.sub_mul_left_left_iff]
    exact h
  rw [show P^2-v*P^2*Q = u*P^2 * (payload P Q n:ℤ) by linear_combination -P^2*e] at g
  exact g.of_mul_left_left

def shifted (α : ℤ) (T : ℕ) (ζ : ℂ) : ℝ := (traceRoot ζ-α)/T

/-- Removing the *full* primitive modulus makes the archimedean approximation
    error independent of its size. -/
lemma reduced_error {α k : ℤ} (hp : Admissible P Q) (hn : 30<n)
    (h : Close P Q n ζ) (e : P^2=α*Q+payload P Q n*k) :
    |(k:ℝ) - shifted α (payload P Q n) ζ * (Q:ℝ)| * B P Q ^ depth n ≤ 2^n := by
  let T := payload P Q n
  have pos : 0<(T:ℝ) := Nat.cast_pos.mpr (payload_positive hp hn)
  have ee : (P:ℝ)^2=α*(Q:ℝ)+(T:ℝ)*k := by exact_mod_cast e
  have id : (P:ℝ)^2-traceRoot ζ*(Q:ℝ) =
      (T:ℝ)*((k:ℝ)-shifted α T ζ*(Q:ℝ)) := by
    rw [ee,shifted];field_simp;ring
  have b := h.2
  rw [id,abs_mul,abs_of_pos pos,mul_assoc,mul_comm (2^n:ℝ)] at b
  exact (mul_le_mul_iff_right₀ pos).mp b

/-- The reduced fraction satisfies Legendre's strict continued-fraction
    criterion once the explicit low-height interval is left. -/
theorem legendre {α k : ℤ} (hp : Admissible P Q) (hn : 30<n)
    (h : Close P Q n ζ) (e : P^2=α*Q+payload P Q n*k)
    (big : 2^(n+1) < B P Q ^ (depth n-1)) :
    |shifted α (payload P Q n) ζ - (k:ℝ)/Q| < 1/(2*|(Q:ℝ)|^2) := by
  have bd := reduced_error hp hn h e
  have hh : 0<B P Q := lt_of_lt_of_le zero_lt_one (B_ge hp)
  have nq : (Q:ℝ) ≠ 0 := by exact_mod_cast hp.2.1
  have pq := abs_pos.mpr nq
  have x := depth_ge hn
  rw [show depth n = (depth n-1)+1 by omega,pow_succ,← mul_assoc,mul_right_comm] at bd
  have lg : 2 * (2:ℝ)^n < B P Q ^ (depth n-1) := by rwa [mul_comm,← pow_succ]
  have tight : |(k:ℝ) - shifted α (payload P Q n) ζ * (Q:ℝ)| * B P Q < 1 / 2 := by
    apply (mul_lt_mul_iff_left₀ (pow_pos hh (depth n-1))).mp
    exact bd.trans_lt (by linarith)
  have q := (mul_le_mul_of_nonneg_left
    (show |(Q:ℝ)| ≤ B P Q from le_max_right _ _) (abs_nonneg _)).trans_lt tight
  rw [← mul_div_cancel_right₀ (shifted α (payload P Q n) ζ) nq,← sub_div,abs_div,abs_sub_comm]
  apply (div_lt_div_iff₀ pq (by positivity)).mpr
  nlinarith only [mul_lt_mul_of_pos_right q pq]

#print axioms legendre
#print axioms coefficient_lift

end Granville.Rigidity29
