import GapBuild

/-! At infinity the only improved local bound needed is inside the disk. -/
noncomputable section
open NumberField Finset Polynomial
open scoped Classical
namespace FirstPrimes.HeightGap

variable {K : Type*} [Field K] {P : ℤ[X]} {r d k : ℕ} {z : K} {R T : ℝ}

theorem evaluate_weighted (v : InfinitePlace K) (hp : P.natDegree ≤ r)
    (hR : 1 ≤ R*T) (ht : v z ≤ T) :
    v (ev z P) ≤ weightedSize P r R * T^r := by
  have hx : 0 ≤ v z := v.1.nonneg z
  have ht' := hx.trans ht
  have hr : 0 ≤ R := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn.le ht']
  unfold ev weightedSize
  rw [eval₂_eq_sum_range,sum_mul]
  apply (show v (∑ i ∈ range (P.natDegree+1), (Int.castRingHom K) (P.coeff i)*z^i) ≤
      ∑ i ∈ range (P.natDegree+1), v ((Int.castRingHom K) (P.coeff i)*z^i)
    from v.1.sum_le _ _).trans
  apply (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hp))
    (fun i _ _ => show 0 ≤ v ((Int.castRingHom K) (P.coeff i)*z^i) from v.1.nonneg _)).trans
  apply sum_le_sum
  intro i hi
  have hl := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Int.coe_castRingHom,map_mul,map_pow,inf_int,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (pow_le_pow_left₀ hx ht i).trans
  have e : R^(r-i) * T^r = (R*T)^(r-i) * T^i := by
    rw [mul_pow,mul_assoc,←pow_add,Nat.sub_add_cancel hl]
  rw [e]
  exact le_mul_of_one_le_left (pow_nonneg ht' _) (one_le_pow₀ hR)

theorem product_growth {u w y L D N : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hrt : 1 ≤ R*T)
    (h₁ : u ≤ L*N*D*T^r) (h₂ : w ≤ y*(N*T^r))
    (h₃ : y^2 ≤ (L*D)^2 * (R*T)^d) :
    (u+w)^2 ≤ (2*L*N*D)^2 * T^(r*2)*(R*T)^d := by
  have h₄ := (pow_le_pow_left₀ hu h₁ 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (n := d) hrt))
  have h₅ := pow_le_pow_left₀ hw h₂ 2
  rw [mul_pow] at h₅
  have h₆ := h₅.trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))
  rw [pow_mul]
  linarith only [h₄,h₆,sq_nonneg (u-w)]

theorem global_growth {u W x : ℝ}
    (hr : 1 ≤ R) (hk : d ≤ k*2)
    (ht : 0 ≤ T) (htu : T ≤ max x 1)
    (hu : u^2 ≤ W^2 * T^(r*2)*(R*T)^d) :
    u^2 ≤ (W*R^k)^2 * (max x 1)^(r*2+d) := by
  have hr' := zero_le_one.trans hr
  rw [mul_pow] at hu
  rw [mul_pow,←pow_mul,pow_add]
  apply hu.trans
  calc
    _ = W^2 * R^d * (T^(r*2) * T^d) := by ring
    _ ≤ _ := by gcongr; assumption

theorem local_growth {u W : ℝ} (hW : 0 ≤ W)
    (hk : d ≤ k*2) (ht : 0 ≤ T) (hrt : 1 ≤ R*T) (hr : 1 ≤ R)
    (hu : u^2 ≤ W^2*T^(r*2)*(R*T)^d) :
    u ≤ W*R^k*T^(r+k) := by
  have hr' := zero_le_one.trans hr
  apply le_of_sq_le_sq _ (by positivity)
  apply hu.trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hrt hk)
    (mul_nonneg (sq_nonneg _) (pow_nonneg ht _))).trans_eq
  rw [mul_pow,pow_add]
  ring

variable {c y : K} {F A B : ℤ[X]} {m : ℤ} {C ρ : ℝ}

def prefactor (d r : ℕ) (C ρ : ℝ) : ℝ :=
  2 * 2^C * 2^(Mbits d r C ρ + bits r) * 2^((d:ℝ)/2)

theorem combined_growth (v : InfinitePlace K) (hb : Built F A B m d r C ρ)
    (hm : |(m:ℝ)| = 2^(2*C)) (hc : c^2 = (m:K)) (hy : y^2 = ev z F)
    (hf : F.natDegree ≤ d) (hF : weightedSize F d (2^ρ) ≤ 2^(2*C+d+d*ρ))
    (ht : v z ≤ T) (hrt : 1 ≤ 2^ρ*T) (b : Bool) :
    v (candidate c y z A B b)^2 ≤ (prefactor d r C ρ)^2*T^(r*2)*(2^ρ*T)^d := by
  let L := (2:ℝ)^C
  let N := (2:ℝ)^(Mbits d r C ρ + bits r)
  let D := (2:ℝ)^((d:ℝ)/2)
  have hL : 0 < L := by unfold L; positivity
  have ht' : 0 ≤ T := le_trans (v.1.nonneg _) ht
  have he : v c ≤ L := by
    apply le_of_sq_le_sq _ hL.le
    rw [← map_pow,hc,inf_int,hm,show L^2=2^(2*C) by
      unfold L; rw [sq,← Real.rpow_add (by norm_num : (0:ℝ)<2),two_mul]]
  have ha : v (ev z A) ≤ N*D*T^r := by
    apply (evaluate_weighted v hb.degA hrt ht).trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht' _)
    apply hb.wa.trans_eq
    exact Real.rpow_add (by norm_num : (0:ℝ)<2) _ _
  have hB := (evaluate_weighted v hb.degB hrt ht).trans
    (mul_le_mul_of_nonneg_right hb.wb (pow_nonneg ht' _))
  have hy' : v y ^ 2 ≤ (L*D)^2*(2^ρ*T)^d := by
    rw [← map_pow,hy]
    apply (evaluate_weighted v hf hrt ht).trans
    apply (mul_le_mul_of_nonneg_right hF (pow_nonneg ht' _)).trans_eq
    unfold L D
    rw [mul_pow (2^ρ) T d,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
      ←Real.rpow_add (by norm_num : (0:ℝ)<2),sq,←Real.rpow_add (by norm_num : (0:ℝ)<2),
      ←mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 2
    ring
  have hsub : v (candidate c y z A B b) ≤ v c*v (ev z A)+v y*v (ev z B) := by
    change v (c*ev z A - (if b then y else -y)*ev z B) ≤ _
    rw [sub_eq_add_neg]
    apply (show v (c*ev z A + -((if b then y else -y)*ev z B)) ≤
      v (c*ev z A) + v (-((if b then y else -y)*ev z B)) from v.1.add_le _ _).trans
    have hneg (u : K) : v (-u) = v u := v.1.map_neg u
    rw [hneg,map_mul,map_mul]
    cases b <;> simp [hneg]
  apply (pow_le_pow_left₀ (show 0 ≤ v (candidate c y z A B b) from v.1.nonneg _) hsub 2).trans
  have hca := mul_le_mul he ha (show 0 ≤ v (ev z A) from v.1.nonneg _) hL.le
  have hyb := mul_le_mul_of_nonneg_left hB (show 0 ≤ v y from v.1.nonneg _)
  exact product_growth (mul_nonneg (v.1.nonneg _) (v.1.nonneg _))
    (mul_nonneg (v.1.nonneg _) (v.1.nonneg _)) hrt
    (by simpa only [mul_assoc] using hca) hyb hy'


theorem prefactor_bits (v : InfinitePlace K) (hm : |(m:ℝ)| = 2^(2*C)) (hd : d ≤ r)
    (ρ : ℝ) :
    prefactor d r C ρ * ((2:ℝ)^ρ)^(r-d+1) * (v (4*(m:K)))^(r-d+1) =
      2^(E d r (bits r) C ρ) := by
  have h := q_cost hm ρ
  have hv : v (4*(m:K)) = |((4*m:ℤ):ℝ)| := by
    simpa only [Int.cast_mul,Int.cast_ofNat] using inf_int v (4*m)
  rw [hv,mul_assoc,mul_comm (((2:ℝ)^ρ)^(r-d+1)),←mul_pow,h,
     ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),Nat.cast_add,Nat.cast_sub hd,Nat.cast_one]
  unfold prefactor E Mbits cost
  rw [show (2:ℝ)*2^C=2^(1+C) by rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]]
  repeat rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 1
  ring

def Inner (z y c : K) (A B : ℤ[X]) (d r : ℕ) (C ρ : ℝ) : Prop :=
  ∀ v : InfinitePlace K, (2:ℝ)^ρ * v z < 1 → ∃ b,
    v (candidate c y z A B b) ≤ prefactor d r C ρ * ((2:ℝ)^ρ)^(r-d+1) * v z ^ (r+(r-d+1))

theorem archimedean (hb : Built F A B m d r C ρ)
    (hm : |(m:ℝ)| = 2^(2*C)) (hc : c^2 = (m:K)) (hy : y^2 = ev z F)
    (hf : F.natDegree ≤ d) (hF : weightedSize F d (2^ρ) ≤ 2^(2*C+d+d*ρ))
    (hp : 0 ≤ ρ) (hd : d ≤ r) (hk : d ≤ (r-d+1)*2)
    (hi : Inner z y c A B d r C ρ) :
    AtInfinity (candidate c y z A B) (4*(m:K)) z (E d r (bits r) C ρ) r d (r-d+1) := by
  intro v
  let R := (2:ℝ)^ρ
  let W := prefactor d r C ρ
  let k := r-d+1
  let T := max (v z) R⁻¹
  have hr : 1 ≤ R := Real.one_le_rpow (by norm_num) hp
  have hr' := zero_lt_one.trans_le hr
  have hx : 0 ≤ v z := v.1.nonneg _
  have ht : v z ≤ T := le_max_left _ _
  have htu : T ≤ max (v z) 1 :=
    max_le_max le_rfl (inv_le_one_of_one_le₀ hr)
  have hrt : 1 ≤ R*T :=
    by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hr').mp (le_max_right _ _)
  have hW : 0 ≤ W := by unfold W prefactor; positivity
  have hG := combined_growth v hb hm hc hy hf hF ht hrt
  have hsmall : ∃ b, v (candidate c y z A B b) ≤ W*R^k * v z^(r+k) := by
    rcases lt_or_ge (R*v z) 1 with hs|hs
    · exact hi v hs
    exact ⟨true, local_growth hW hk hx hs hr
      (combined_growth v hb hm hc hy hf hF le_rfl hs true)⟩
  obtain ⟨a,ha⟩ := hsmall
  have hq : 0 ≤ v (4*(m:K))^k := pow_nonneg (v.1.nonneg _) _
  have he := prefactor_bits v hm hd ρ
  refine ⟨a, fun b _ => ⟨?_,?_⟩⟩
  · rw [←he,mul_pow (v (candidate c y z A B b))]
    apply (mul_le_mul_of_nonneg_right
      (global_growth hr hk (hx.trans ht) htu (hG b)) (sq_nonneg _)).trans_eq
    rw [mul_pow (prefactor _ _ _ _ * _),mul_right_comm]
  intro _ hab
  subst b
  rw [←he]
  exact (mul_le_mul_of_nonneg_right ha hq).trans_eq (mul_right_comm _ _ _)

end FirstPrimes.HeightGap
end
