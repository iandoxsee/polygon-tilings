import Numerator48

/-! Complete the local-integer part of the shared-coordinate argument.
The inputs are the shapes of the multiplication polynomials on primitive
vectors and the existence of common multiples on each rank-one curve.
No elliptic-curve or rank theorem is asserted here. Ian Doxsee used
Astra 6.3 extensively. ChatGPT and Codex assisted with formalization. -/
namespace Numerator48

/-- The denominator Z has exact valuation 2e at three. -/
def Valid (u Z : ℤ) (e : ℕ) : Prop :=
  0 < e ∧ ¬ (3:ℤ) ∣ u ∧ ∃ t : ℤ, Z = 3^(2*e)*t ∧ ¬ (3:ℤ) ∣ t

/-- Homogeneous formulas for a multiplier prime to three, or for tripling.
Y is the resulting denominator. -/
def Update (u Z v Y : ℤ) (m : ℕ) : Prop :=
  ∃ c d : ℤ, v=u^(m^2)+Z^2*c ∧
    ((¬3 ∣ m ∧ Y=Z*((m:ℤ)^2*u^(m^2-1)+Z*d)) ∨
      (m=3 ∧ Y=Z*(3*u^4+Z*d)^2))

private theorem p3 : Prime (3:ℤ) := by
  exact_mod_cast (Nat.prime_iff_prime_int.mp Nat.prime_three)

theorem advance {u Z v Y : ℤ} {e m : ℕ}
    (h : Valid u Z e) (step : Update u Z v Y m) :
    ∃ f, Valid v Y f ∧ (Good v f ↔ Good u e) := by
  obtain ⟨pos,hu,t,zt,ht⟩ := h
  obtain ⟨c,d,vc,mul⟩ := step
  have z9 : 3^2 ∣ Z := zt.symm ▸ (pow_dvd_pow (3:ℤ) (show 2 ≤ 2*e by omega)).trans
    (dvd_mul_right _ t)
  have z3 : 3 ∣ Z := dvd_trans (by norm_num : (3:ℤ) ∣ 3^2) z9
  have hv : ¬(3:ℤ) ∣ v := by
    have zsq : 3 ∣ Z^2 := z3.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    rw [vc,dvd_add_left (dvd_mul_of_dvd_left zsq c)]
    exact fun he => hu (p3.dvd_of_dvd_pow he)
  have num : v ≡ u^(m^2) [ZMOD (3:ℤ)^(4*e)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(t^2*c), ?_⟩
    rw [vc,zt, mul_pow, ← pow_mul,show 2*e*2=4*e by omega]
    ring
  rcases mul with ⟨hm,yd⟩|⟨rfl,yd⟩
  · refine ⟨e,⟨pos,hv,t*((m:ℤ)^2*u^(m^2-1)+Z*d),?_,?_⟩,
      invariant pos hu (.inl ⟨hm,rfl⟩) num⟩
    · rw [yd,zt,mul_assoc]
    · apply p3.not_dvd_mul ht
      rw [dvd_add_left (dvd_mul_of_dvd_left z3 d)]
      apply p3.not_dvd_mul
      · have hmi : ¬(3:ℤ) ∣ (m:ℤ) := by exact_mod_cast hm
        exact fun he => hmi (p3.dvd_of_dvd_pow he)
      · exact fun he => hu (p3.dvd_of_dvd_pow he)
  · obtain ⟨b,hb⟩ := z9
    refine ⟨e+1, ⟨by omega,hv,t*(u^4+3*b*d)^2,?_,?_⟩,
      invariant pos hu (.inr ⟨rfl,rfl⟩) num⟩
    · have hz : 3*u^4+Z*d = 3*(u^4+3*b*d) := by rw [hb]; ring
      rw [yd,hz,zt,show 2*(e+1)=2*e+2 by omega,pow_add]
      ring
    · apply p3.not_dvd_mul ht
      intro he
      have dd := p3.dvd_of_dvd_pow he
      rw [dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ b) d)] at dd
      exact hu (p3.dvd_of_dvd_pow dd)

/-- Finite chains of such updates. -/
inductive Chain : ℤ → ℤ → ℤ → ℤ → Prop where
  | refl (u Z : ℤ) : Chain u Z u Z
  | tail {u Z v Y w X : ℤ} {m : ℕ} : Chain u Z v Y → Update v Y w X m → Chain u Z w X

def Meet (u Z v Y : ℤ) : Prop :=
  ∃ w X, Chain u Z w X ∧ Chain v Y w X

theorem chain_test {u Z v Y : ℤ} {e : ℕ}
    (h : Valid u Z e) (c : Chain u Z v Y) :
    ∃ f, Valid v Y f ∧ (Good v f ↔ Good u e) := by
  induction c with
  | refl => exact ⟨e,h,Iff.rfl⟩
  | tail _ upd ih =>
    obtain ⟨f,hf,if'⟩ := ih
    obtain ⟨g,hg,ig⟩ := advance hf upd
    exact ⟨g,hg,ig.trans if'⟩

theorem exponent_le {u Z : ℤ} {e f : ℕ} (he : Valid u Z e) (hf : Valid u Z f) : e ≤ f := by
  obtain ⟨_,_,t,et,_⟩ := he
  obtain ⟨_,_,s,fs,hs⟩ := hf
  by_contra! bigger
  have d : (3:ℤ)^(2*f)*3 ∣ 3^(2*e)*t := by
    rw [← pow_succ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [← et,fs, Int.mul_dvd_mul_iff_left (by positivity : (3:ℤ)^(2*f) ≠ 0)] at d
  exact hs d

theorem meet_test {u Z v Y : ℤ} {e f : ℕ}
    (left : Valid u Z e) (right : Valid v Y f) (join : Meet u Z v Y) :
    Good u e ↔ Good v f := by
  obtain ⟨w,X,c,d⟩ := join
  obtain ⟨i,hi,ii⟩ := chain_test left c
  obtain ⟨j,hj,jj⟩ := chain_test right d
  have eq := le_antisymm (exponent_le hi hj) (exponent_le hj hi)
  subst j
  exact ii.symm.trans jj

/-- A single primitive coordinate cannot be connected to both reference
coordinates through the respective multiplication formulas. -/
theorem no_shared {u Z : ℤ} {e : ℕ} (uv : Valid u Z e)
    (first : Meet u Z 7777 36)
    (second : Meet u Z 91528321 11696400) : False := by
  have m := meet_test uv (show Valid 7777 36 1 from
    ⟨by decide,by decide,4,by decide,by decide⟩) first
  have n := meet_test uv (show Valid 91528321 11696400 2 from
    ⟨by decide,by decide,144400,by decide,by decide⟩) second
  exact distinct.2 (n.mp (m.mpr distinct.1))


theorem split_three (v : ℕ) (hv : 0 < v) :
    ∃ e t : ℕ, v=3^e*t ∧ ¬3∣t := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases d : 3 ∣ v
    · obtain ⟨b,rfl⟩ := d
      obtain ⟨e,t,eq,ht⟩ := ih b (by omega) (by omega)
      exact ⟨e+1,t,by rw [pow_succ', mul_assoc,←eq],ht⟩
    · exact ⟨0,v,by simp,d⟩

theorem no_shared_fraction {u : ℤ} {v : ℕ} (hv : 0 < v) (hu : ¬(3:ℤ) ∣ u)
    (dv : 6 ∣ v)
    (first : Meet u ((v:ℤ)^2) 7777 36)
    (second : Meet u ((v:ℤ)^2) 91528321 11696400) : False := by
  obtain ⟨e,t,eq,ht⟩ := split_three v hv
  have ep : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega,pow_zero,one_mul] at eq
    omega
  have hti : ¬(3:ℤ) ∣ (t:ℤ) := by exact_mod_cast ht
  refine no_shared (e:=e) ⟨ep,hu,(t:ℤ)^2,?_,fun d => hti (p3.dvd_of_dvd_pow d)⟩ first second
  rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,←pow_mul,mul_comm e 2]

#print axioms advance
#print axioms chain_test
#print axioms exponent_le
#print axioms meet_test
#print axioms no_shared
#print axioms split_three
#print axioms no_shared_fraction
end Numerator48
