import Mathlib.RingTheory.Ideal.Int
import RealContact
import LocalInput

noncomputable section
open NumberField IsDedekindDomain Real LucasContact
open scoped WithZero NNReal
namespace Granville

variable {F : Type} [Field F] [NumberField F]
abbrev SpecF (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)
variable (v : SpecF F)

def N := (v.asIdeal.absNorm : ℝ)
def W := Real.log (N v) / Module.finrank ℚ F
def q := v.valuation F
abbrev A := (q v).integer
abbrev av := FinitePlace.mk v

lemma N_gt : 1 < N v := by unfold N; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
lemma N_pos : 0 < N v := zero_lt_one.trans (N_gt v)
lemma W_nonneg : 0 ≤ W v := div_nonneg (log_nonneg (N_gt v).le) (by positivity)

lemma av_eq (x : F) :
    av v x = (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
      (q v x) : ℝ) := by
  exact FinitePlace.norm_embedding' v x

lemma val_le (x y : F) : av v x ≤ av v y ↔ q v x ≤ q v y := by
  rw [av_eq, av_eq]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le

lemma av_one (x : F) : av v x = 1 ↔ q v x = 1 := by
  simpa only [map_one, le_antisymm_iff] using and_congr (val_le v x 1) (val_le v 1 x)

lemma discrete {x : F} (hx : av v x < 1) : av v x ≤ (N v)⁻¹ := by
  by_cases h : x = 0
  · rw [h, map_zero]; exact inv_nonneg.mpr (N_pos v).le
  have nz : q v x ≠ 0 := by simpa [q] using h
  have eq : av v x = N v ^ Multiplicative.toAdd (WithZero.unzero nz) := by
    rw [av_eq, WithZeroMulInt.toNNReal_neg_apply _ nz, NNReal.coe_zpow, NNReal.coe_natCast]
    rfl
  rw [eq] at hx ⊢
  have hneg : Multiplicative.toAdd (WithZero.unzero nz) < 0 := by
    by_contra! hn
    exact hx.not_ge (one_le_zpow₀ (N_gt v).le hn)
  simpa using zpow_le_zpow_right₀ (N_gt v).le
    (show Multiplicative.toAdd (WithZero.unzero nz) ≤ -1 by omega)

lemma one_unit {x : F} (hx : x ≠ 0) (hc : av v x < 1) :
    W v ≤ localMass x (av v) := by
  have h := discrete v hc
  unfold W localMass
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp : 0 < av v x := FinitePlace.pos_iff.mpr hx
  rw [map_inv₀]
  exact le_trans (log_le_log (N_pos v) ((le_inv_comm₀ hp (N_pos v)).mp h)) (by simp [posLog])


def ell := Ideal.absNorm (v.asIdeal.under ℤ)

lemma prime : LayerPrimitive.Prime (ell v) := by
  have h : Nat.Prime (ell v) := Nat.absNorm_under_prime _
  exact ⟨h.one_lt,fun _ hd => (Nat.dvd_prime h).mp hd⟩

lemma contract (z : ℤ) : av v (z:F) < 1 ↔ (ell v:ℤ) ∣ z := by
  have a := FinitePlace.norm_lt_one_iff_mem F v (z : 𝓞 F)
  rw [map_intCast] at a
  exact a.trans Int.cast_mem_ideal_iff

lemma av_int (z : ℤ) : av v (z:F) ≤ 1 := by
  have a := FinitePlace.norm_le_one F v (z : 𝓞 F)
  rw [map_intCast] at a
  exact a

lemma aval (x : A v) : av v (x:F) ≤ 1 := by
  have h := (val_le v (x:F) 1).mpr (by rw [map_one]; exact x.property)
  rwa [map_one] at h

lemma into {x : F} (h : av v x ≤ 1) : x ∈ A v := by
  have a := (val_le v x 1).mp (by rwa [map_one])
  rw [map_one] at a
  exact a

lemma simple_div {rho : A v} (h : av v (rho:F) = (N v)⁻¹) (x : A v) :
    Div rho x ↔ av v (x:F) < 1 := by
  have hp : 0 < av v (rho:F) := by rw [h]; exact inv_pos.mpr (N_pos v)
  have nz := FinitePlace.pos_iff.mp hp
  constructor
  · rintro ⟨y,rfl⟩
    change av v ((rho:F)*(y:F)) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hp.le (aval v y))
      (h.trans_lt (inv_lt_one_of_one_lt₀ (N_gt v)))
  intro hx
  have t : av v ((x:F)/(rho:F)) ≤ 1 := by
    rw [map_div₀, div_le_iff₀ hp, one_mul, h]
    exact discrete v hx
  exact ⟨⟨_,into v t⟩, Subtype.ext (show (x:F) = (rho:F)*((x:F)/(rho:F)) by
    rw [mul_div_cancel₀ _ nz])⟩

def lucasPlace (rho : A v) (h : av v (rho:F) = (N v)⁻¹) : LucasContact.Place (A v) (ell v) where
  «π» := rho
  nonzero := by
    have hp := inv_pos.mpr (N_pos v)
    intro he
    rw [he] at h
    exact hp.ne' (h.symm.trans (map_zero (av v)))
  domain := fun _ _ => mul_eq_zero.mp
  prime := by
    intro x y a
    rw [simple_div v h] at a
    rw [simple_div v h, simple_div v h]
    change av v ((x:F)*(y:F)) < 1 at a
    rw [map_mul] at a
    by_contra! hn
    exact a.not_ge (one_le_mul_of_one_le_of_one_le hn.1 hn.2)
  contraction := by
    intro z
    rw [simple_div v h]
    simpa using contract v z
#print axioms lucasPlace

lemma repeated {x : F} (nz : x ≠ 0) (hc : av v x < 1)
    (ns : av v x ≠ (N v)⁻¹) : 2 * W v ≤ localMass x (av v) := by
  have ht := lt_of_le_of_ne (discrete v hc) ns
  have hn : q v x ≠ 0 := by simpa [q] using nz
  let e := Multiplicative.toAdd (WithZero.unzero hn)
  have eq : av v x = N v ^ e := by
    rw [av_eq, WithZeroMulInt.toNNReal_neg_apply _ hn, NNReal.coe_zpow, NNReal.coe_natCast]
    rfl
  have he : e < -1 := by
    apply (zpow_lt_zpow_iff_right₀ (N_gt v)).mp
    simpa [← eq] using ht
  have b : (N v)^2 ≤ av v x⁻¹ := by
    rw [map_inv₀, eq, ← zpow_neg, ← zpow_natCast]
    exact zpow_le_zpow_right₀ (N_gt v).le (by omega)
  unfold W localMass
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have a := log_le_log (pow_pos (N_pos v) 2) b
  rw [log_pow, Nat.cast_ofNat] at a
  exact a.trans (by simp [posLog])

lemma no_square {rho : A v} (h : av v (rho:F) = (N v)⁻¹) :
    ¬ Div (rho*rho) rho := by
  have nz : rho ≠ 0 := (lucasPlace v rho h).nonzero
  rintro ⟨b,hb⟩
  rw [mul_assoc] at hb
  conv_lhs at hb => rw [← mul_one rho]
  have hd : Div rho 1 := ⟨b, mul_left_cancel₀ nz hb⟩
  have := (simple_div v h 1).mp hd
  exact lt_irrefl _ (by simpa using this : (1:ℝ) < 1)

variable {P Q : ℤ} {m n k : ℕ}
def badNumber (P Q : ℤ) (n : ℕ) : ℤ := 2*n*Q*(P^2-4*Q)

structure FieldData (P Q : ℤ) (m : ℕ) (F : Type) [Field F] [NumberField F] where
  a : 𝓞 F
  b : 𝓞 F
  g : F
  z : F
  sum : (P:F) = (a:F)+b
  prod : (Q:F) = (a:F)*b
  ratio : (a:F) = g*b
  primitive : ∀ i : ℕ, z^i = 1 ↔ m ∣ i
  notRoot : ∀ j : ℕ, 0 < j → g^j ≠ 1
  gne : g ≠ 0
  hsmall : 1/3 ≤ ht g
  htwo : log 2 ≤ 2 * ht g
  degree : Module.finrank ℚ F ≤ 2*m
  disc : OAI.NumberTheory.Vojta.normalizedLogDiscriminant F / 2 ≤ log (2*m : ℝ) + ht g
  badHt : ∀ n : ℕ, 0 < n → ht (badNumber P Q n : F) ≤ log (8*n : ℝ) + 4*ht g

namespace FieldData
variable (a : FieldData P Q m F)

lemma zpow : a.z^m = 1 := (a.primitive m).mpr (dvd_refl m)

lemma znz (hm : 0 < m) : a.z ≠ 0 := by
  intro hz
  have := a.zpow
  rw [hz, zero_pow hm.ne'] at this
  exact zero_ne_one this

lemma nz (hm : 0 < m) (hk : 0 < k) : a.g^k/a.z ≠ 1 := by
  intro h
  have eq := (div_eq_one_iff_eq (a.znz hm)).mp h
  apply a.notRoot (k*m) (Nat.mul_pos hk hm)
  rw [pow_mul, eq, a.zpow]

lemma unit_z (hm : 0 < m) : av v a.z = 1 := by
  have h := congrArg (av v) a.zpow
  rw [map_pow, map_one] at h
  exact (pow_left_inj₀ (apply_nonneg _ _) zero_le_one hm.ne').mp (h.trans (one_pow _).symm)

lemma unit_g (hq : ¬(ell v:ℤ) ∣ Q) : av v a.g = 1 := by
  have hQ := le_antisymm (av_int v Q) (le_of_not_gt (mt (contract v Q).mp hq))
  rw [a.prod, map_mul] at hQ
  have ha : av v (a.a:F) ≤ 1 := FinitePlace.norm_le_one F v a.a
  have hb : av v (a.b:F) ≤ 1 := FinitePlace.norm_le_one F v a.b
  have hA := ha.antisymm (hQ.symm.le.trans (mul_le_of_le_one_right (apply_nonneg _ _) hb))
  rw [hA, one_mul] at hQ
  rw [a.ratio, map_mul, hQ, mul_one] at hA
  exact hA

def ValidRow (k : ℕ) (r : Row P Q k m) : Prop :=
  r.weight = 1 ∧ (r.mult:ℝ)*W v ≤ localMass (1-a.g^k/a.z) (av v) ∧
  ∀ p s : ℕ, p ∣ k → (Row.rootWeight p s r : ℝ)*W v ≤ localMass (1-a.g^(k/p)/a.z^s) (av v)

lemma valid (hm : 0 < m) (hk : 0 < k) (free : ¬ell v ∣ m)
    (hq : ¬ (ell v:ℤ) ∣ Q) (hd : ¬ (ell v:ℤ) ∣ P^2-4*Q)
    (hc : av v (1-a.g^k/a.z) < 1) : ∃ r, a.ValidRow v k r := by
  classical
  by_cases h : av v (1-a.g^k/a.z) = (N v)⁻¹
  · let u : A v := ⟨a.g, into v (a.unit_g v hq).le⟩
    let z : A v := ⟨a.z, into v (a.unit_z v hm).le⟩
    let x : A v := ⟨a.g^k/a.z, into v (by rw [map_div₀, map_pow, a.unit_g v hq, a.unit_z v hm,
      one_pow, div_one])⟩
    let aa : A v := ⟨a.a, into v (FinitePlace.norm_le_one F v a.a)⟩
    let bb : A v := ⟨a.b, into v (FinitePlace.norm_le_one F v a.b)⟩
    have hx : av v ((1-x:A v):F) = (N v)⁻¹ := h
    let pl := lucasPlace v (1-x) hx
    have hs : SimpleAt pl x := ⟨⟨1,(mul_one (1-x)).symm⟩,no_square v hx⟩
    have sm : (P:A v) = aa+bb := by
      apply Subtype.ext
      simpa [aa,bb] using a.sum
    have pr : (Q:A v) = aa*bb := by
      apply Subtype.ext
      simpa [aa,bb] using a.prod
    have primitive (i : ℕ) : z^i = 1 ↔ m ∣ i := by
      rw [← a.primitive i]
      exact Subtype.ext_iff
    have target : u^k = z*x := Subtype.ext (show a.g^k = a.z*(a.g^k/a.z) from
      (mul_div_cancel₀ _ (a.znz hm)).symm)
    obtain ⟨d,c,_,hp,hu,hz⟩ := fromContact pl (prime v) free hk hm hq hd sm pr
      (show aa = u*bb from Subtype.ext a.ratio) primitive target hs
    let r : Row P Q k m := ⟨1,1,by decide,d,ell v,A v,inferInstance,fun _ => c⟩
    refine ⟨r,rfl,?_,?_⟩
    · simpa [r] using one_unit v (sub_ne_zero.mpr (a.nz hm hk).symm) hc
    intro p s pk
    by_cases hit : r.hit p s
    · have hhit := hit
      obtain ⟨_,ht⟩ := hit
      change Div c.place.«π» (c.g^(k/p)-c.z^s) at ht
      rw [hp,hu,hz] at ht
      have lt := (simple_div v hx (u^(k/p)-z^s)).mp ht
      change av v (a.g^(k/p)-a.z^s) < 1 at lt
      have t : av v (1-a.g^(k/p)/a.z^s) < 1 := by
        rw [one_sub_div (pow_ne_zero s (a.znz hm)), map_div₀, map_pow, a.unit_z v hm, one_pow, div_one,
          ← neg_sub, map_neg_eq_map]
        exact lt
      have ne : 1-a.g^(k/p)/a.z^s ≠ 0 := by
        intro hh
        have hz' := (div_eq_one_iff_eq (pow_ne_zero s (a.znz hm))).mp (sub_eq_zero.mp hh).symm
        apply a.notRoot ((k/p)*m) (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hk pk)
          (Nat.pos_of_dvd_of_pos pk hk)) hm)
        rw [pow_mul,hz',← pow_mul,Nat.mul_comm s m,pow_mul,a.zpow,one_pow]
      simpa [Row.rootWeight,hhit,show r.weight=1 from rfl] using one_unit v ne t
    simp only [Row.rootWeight, if_neg hit,Nat.cast_zero,zero_mul]
    exact div_nonneg posLog_nonneg (by positivity)
  · let r : Row P Q k m := ⟨1,2,by decide,0,0,A v,inferInstance,fun hh => by contradiction⟩
    refine ⟨r,rfl,?_,?_⟩
    · simpa [r] using repeated v (sub_ne_zero.mpr (a.nz hm hk).symm) hc h
    intro p s pk
    have nh : ¬r.hit p s := by simp [Row.hit,r]
    simp only [Row.rootWeight, if_neg nh, Nat.cast_zero, zero_mul]
    exact div_nonneg posLog_nonneg (by positivity)

end FieldData
end Granville

