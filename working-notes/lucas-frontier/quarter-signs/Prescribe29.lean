import Permutation29

namespace Granville.Permutation29
open LayerPrimitive Audit27 Audit28 ExceptionAudit

variable {P Q W S : ℤ} {n t p : ℕ}

theorem prescribe (hp : Admissible P Q) (hn : 12<n) (h : t ∣ payload P Q n)
    (w : IsCoprime (t:ℤ) W) (wp : 0<W) (pw : P ∣ W)
    (k : ℕ) (b B : ℤ) :
    ∃ S : ℤ, B<S ∧ Admissible P S ∧ (t:ℤ)*W ∣ S-Q ∧
      ∃ z : ℤ, U P S n = t*(b + (t:ℤ)^k*z) := by
  obtain ⟨x,hx⟩ := (permutation hp hn h w k).2 (b:ZMod (t^k))
  let a : ℤ := x.cast
  change (digit P Q W n t a : ZMod (t^k)) = ↑b at hx
  have tp : 0 < (t:ℤ) := by exact_mod_cast pos hp hn h
  let N := max B (P^2)
  let d := N - (Q + t*W*a)
  let z := |d|+1
  let y := a + (t:ℤ)^k*z
  let S := line Q W t y
  have big : N < S := by
    have q : 1 ≤ (t:ℤ)*W*(t:ℤ)^k := by
      have : 0 < (t:ℤ)*W*(t:ℤ)^k := by positivity
      omega
    have zpos : 0 < z := by unfold z; positivity
    have w' := le_mul_of_one_le_left zpos.le q
    have l : N-(Q+t*W*a) < z := (le_abs_self d).trans_lt (by unfold z; omega)
    unfold S line y
    linarith only [l,w']
  have large : P^2 < S := lt_of_le_of_lt (le_max_right _ _) big
  have div : (t:ℤ)*W ∣ S-Q := ⟨y,by unfold S line; ring⟩
  have ps := dvd_trans pw (dvd_trans (dvd_mul_left W (t:ℤ)) div)
  have cop : IsCoprime P S := by
    obtain ⟨k',hk⟩ := ps
    rw [show S = Q + k'*P by linarith]
    exact hp.2.2.1.add_mul_right_right _
  have adm : Admissible P S := by
    rw [admissible_iff]
    exact ⟨hp.1,by nlinarith [sq_nonneg P],Int.isCoprime_iff_nat_coprime.mp cop,
      by nlinarith [sq_nonneg P],large.ne⟩
  have dy := (precision hp hn h w k a y).mpr (show (t:ℤ)^k ∣ y-a from
    ⟨z, by unfold y; ring⟩)
  have da := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hx.symm
  rw [Nat.cast_pow] at da
  obtain ⟨v,hv⟩ := dvd_add dy da
  rw [sub_add_sub_cancel] at hv
  refine ⟨S,lt_of_le_of_lt (le_max_left _ _) big,adm,div,v,?_⟩
  rw [← sub_eq_iff_eq_add'.mp hv, digit_eq h hn]

/-- Every power t^e, with a cofactor prime to t, occurs in the same
initial class. The auxiliary congruence W may be as large as desired. -/
theorem exact_depth (hp : Admissible P Q) (hn : 12<n) (h : t ∣ payload P Q n)
    (w : IsCoprime (t:ℤ) W) (wp : 0<W) (pw : P ∣ W)
    (e : ℕ) (B : ℤ) :
    ∃ S : ℤ, B<S ∧ Admissible P S ∧ (t:ℤ)*W ∣ S-Q ∧
      ∃ z : ℤ, IsCoprime (t:ℤ) z ∧ U P S n = (t:ℤ)^(e+1)*z := by
  obtain ⟨S,l,a,s,z,u⟩ := prescribe hp hn h w wp pw (e+1) ((t:ℤ)^e) B
  refine ⟨S,l,a,s,1+(t:ℤ)*z,?_,?_⟩
  · exact ⟨-z,1,by ring⟩
  rw [u]
  ring

lemma mem_payload (hp : Admissible P Q) (hn : 12<n) (pr : LayerPrimitive.Prime p)
    (disc : ¬(p:ℤ) ∣ P^2-4*Q)
    (first : ∀ j, 0<j → j<n → ¬(p:ℤ) ∣ U P Q j)
    (hit : (p:ℤ) ∣ U P Q n) : p ∣ payload P Q n := by
  have n0 : 0<n := by omega
  obtain ⟨A,C,la,e⟩ := actual P Q n0 (hp.2.2.2.2 n n0)
  obtain ⟨off,tr⟩ := to_layer n0 la pr disc first hit
  have v : p ∣ A.natAbs := by simpa using (tr 1).mp (by simpa)
  rw [Audit27.split n A.natAbs] at v
  rw [payload, ← e]
  exact (pr.split v).resolve_left (fun g => off (dvd_trans g (Nat.gcd_dvd_left _ _)))

lemma primitive_iff (hp : Admissible P Q) (hn : 12<n) (pr : LayerPrimitive.Prime p) :
    p ∣ payload P Q n ↔
      ¬(p:ℤ) ∣ P^2-4*Q ∧ (∀ j, 0<j → j<n → ¬(p:ℤ) ∣ U P Q j) ∧ (p:ℤ) ∣ U P Q n := by
  constructor
  · intro hit
    obtain ⟨_,_,d,l⟩ := prime_data hp hn pr hit
    exact ⟨d,fun j hj h x => Nat.not_dvd_of_pos_of_lt hj h ((l j).mp x),
      (l n).mpr (dvd_refl _)⟩
  · exact fun ⟨d,f,h⟩ => mem_payload hp hn pr d f h

lemma keep (hp : Admissible P Q) (hs : Admissible P S) (hn : 12<n)
    (pr : LayerPrimitive.Prime p) (sm : (p:ℤ) ∣ S-Q) :
    p ∣ payload P S n ↔ p ∣ payload P Q n := by
  have law (j : ℕ) : (p:ℤ) ∣ U P S j ↔ (p:ℤ) ∣ U P Q j := by
    have d := congr_Q P Q S sm j
    exact ⟨fun r => by simpa using dvd_sub r d, fun r => by simpa using dvd_add d r⟩
  have dis : (p:ℤ) ∣ P^2-4*S ↔ (p:ℤ) ∣ P^2-4*Q := by
    have d := dvd_mul_of_dvd_right sm (4:ℤ)
    constructor
    · intro a
      convert dvd_add a d using 1
      ring
    · intro a
      convert dvd_sub a d using 1
      ring
  rw [primitive_iff hp hn pr,primitive_iff hs hn pr,dis]
  simp only [law]

#print axioms prescribe
#print axioms exact_depth
#print axioms keep
end Granville.Permutation29
