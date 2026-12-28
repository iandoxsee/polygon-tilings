import FirstPrimes.Cyclic

/-! Construct the square ideal explicitly. No splitting or ramification theorem
is needed. The final passage to elements uses principality. -/
namespace FirstPrimes.Descent
open FirstPrimes.Powers Ideal
open FirstPrimes.Index25 (O θ F)
open FirstPrimes.Cyclic

noncomputable section

def J (x d : ℤ) (n : ℕ) : Ideal O :=
  Ideal.span {B x d} ⊔ Ideal.span {(n:O)}

variable [IsDedekindDomain O]

theorem norm_J (x d : ℤ) (cop : IsCoprime x d) (n : ℕ) (pos : 0 < n)
    (hn : (n:ℤ) ∣ homogenized x d) : absNorm (J x d n) = n := by
  have hb : B x d ∈ J x d n := Ideal.mem_sup_left (mem_span_singleton_self _)
  have he : (n:O) ∈ J x d n := Ideal.mem_sup_right (mem_span_singleton_self _)
  obtain ⟨fin,le⟩ := upper x d cop _ hb n pos he
  obtain ⟨f,hf⟩ := evaluation x d cop n ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn)
  have h : J x d n ≤ RingHom.ker f := by
    apply sup_le
    · exact (span_singleton_le_iff_mem _).mpr hf
    · rw [span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  exact le.antisymm (lower _ n f h)

private lemma eq_of_index {I K : Ideal O} (h : I ≤ K) (hp : 0 < absNorm K)
    (he : absNorm I = absNorm K) : I = K := by
  obtain ⟨L, rfl⟩ := Ideal.dvd_iff_le.mpr h
  rw [map_mul] at he
  have hL : absNorm L = 1 := Nat.eq_of_mul_eq_mul_left hp (by rwa [mul_one])
  rw [Ideal.absNorm_eq_one_iff.mp hL, ← Ideal.one_eq_top, mul_one]

omit [IsDedekindDomain O] in
theorem J_mul_le (x d : ℤ) (a b : ℕ) : J x d a * J x d b ≤ J x d (a*b) := by
  unfold J
  rw [Ideal.sup_mul, Ideal.mul_sup (Ideal.span {(a:O)}), span_singleton_mul_span_singleton (a:O) (b:O),
    Nat.cast_mul]
  apply sup_le
  · exact le_trans Ideal.mul_le_right le_sup_left
  · apply sup_le
    · exact le_trans Ideal.mul_le_left le_sup_left
    · exact le_sup_right

theorem J_mul (x d : ℤ) (cop : IsCoprime x d) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : ((a*b : ℕ) : ℤ) ∣ homogenized x d) : J x d a * J x d b = J x d (a*b) := by
  have hk := norm_J x d cop (a*b) (Nat.mul_pos ha hb) h
  apply eq_of_index (J_mul_le x d a b) (hk.symm ▸ Nat.mul_pos ha hb)
  rw [hk, map_mul, norm_J x d cop a ha, norm_J x d cop b hb]
  · exact dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) h
  · exact dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) h

omit [IsDedekindDomain O] in
theorem J_full (x d : ℤ) (m : ℕ) (h : homogenized x d = (m:ℤ)) :
    J x d m = Ideal.span {B x d} := by
  have he := Hmem x d _ (Ideal.mem_span_singleton_self _)
  rw [h, Int.cast_natCast] at he
  exact sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr he)

theorem plain (x d : ℤ) (cop : IsCoprime x d) (n : ℕ) (hn : 0 < n)
    (h : homogenized x d = (n:ℤ)^2) :
    J x d n ^ 2 = Ideal.span {B x d} := by
  have e : homogenized x d = ((n*n:ℕ):ℤ) := by rw [Nat.cast_mul, h, sq]
  rw [sq, J_mul x d cop n n hn hn (dvd_of_eq e.symm), J_full x d _ e]

theorem lambda_norm : absNorm (Ideal.span {(2+θ : O)}) = 5 := by
  have hc : IsCoprime (2:ℤ) (-1) := ⟨0,-1,by decide⟩
  have h := card 2 (-1) hc 5 (by decide) (by decide)
  have e : B 2 (-1) = 2+θ := by simp [B]
  rw [e] at h
  exact h

omit [IsDedekindDomain O] in
theorem root_at_five (f : O →+* ZMod 5) : f (2+θ) = 0 := by
  have h := Cyclic.theta_root
  have hf : F (f θ) = 0 := by
    simpa only [F, map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero]
      using congrArg f h
  rw [map_add, map_ofNat]
  exact (show ∀ t : ZMod 5, F t = 0 → 2+t = 0 by decide) _ hf

theorem five (x d : ℤ) (cop : IsCoprime x d) (h : (5:ℤ) ∣ homogenized x d) :
    J x d 5 = Ideal.span {2+θ} := by
  have h5 : ((5:ℕ):ℤ) ∣ homogenized x d := h
  obtain ⟨f,hf⟩ := evaluation x d cop 5 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h5)
  have he : ((5:ℕ):O) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  obtain ⟨fin,le⟩ := upper x d cop (RingHom.ker f) hf 5 (by decide) he
  have hk : absNorm (RingHom.ker f) = 5 := le.antisymm (lower _ 5 f le_rfl)
  have hp : 0 < absNorm (RingHom.ker f) := hk.symm ▸ (by decide : 0 < 5)
  have hj : J x d 5 ≤ RingHom.ker f :=
    sup_le ((span_singleton_le_iff_mem _).mpr hf) ((span_singleton_le_iff_mem _).mpr he)
  have hl : Ideal.span {2+θ} ≤ RingHom.ker f :=
    (span_singleton_le_iff_mem _).mpr (root_at_five f)
  exact (eq_of_index hj hp ((norm_J x d cop 5 (by decide) h5).trans hk.symm)).trans
    (eq_of_index hl hp (lambda_norm.trans hk.symm)).symm

theorem twisted (x d : ℤ) (cop : IsCoprime x d) (n : ℕ) (hn : 0 < n)
    (h : homogenized x d = 5*(n:ℤ)^2) :
    Ideal.span {2+θ} * J x d n ^ 2 = Ideal.span {B x d} := by
  have e : homogenized x d = ((5*(n*n):ℕ):ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, h, sq]
  have a : ((n*n:ℕ):ℤ) ∣ homogenized x d := by
    rw [e, Nat.cast_mul 5 (n*n)]
    exact dvd_mul_left _ _
  have b : (5:ℤ) ∣ homogenized x d := by rw [h]; exact dvd_mul_right _ _
  rw [← five x d cop b, sq, J_mul x d cop n n hn hn a,
    J_mul x d cop 5 (n*n) (by decide) (Nat.mul_pos hn hn) (dvd_of_eq e.symm),
    J_full x d _ e]

end
end FirstPrimes.Descent
