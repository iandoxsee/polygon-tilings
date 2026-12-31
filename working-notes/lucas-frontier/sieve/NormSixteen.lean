import NormInput
import NormCenter
import NormEven
import NegFactor

/-! At exactly four factors of two, a signed square norm is impossible
for squarefree odd parts carrying the indicated radicals.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.NormSixteen
open CycloFixed SplitLucas
variable {m D E : ℕ} {P Q u t : ℤ}

theorem positive_odd (hm : 3<m) (om : Odd m) (sf : Squarefree m)
    (deg : 4 ∣ m.totient) (co : P.gcd Q=1) (hd : 4*Q<P^2)
    (dd : D∣m) (hu : Odd u) (res : D%4=1)
    (shape : Q=16*(D:ℤ)*u^2) :
    Witness P Q m := by
  have hq : 4 ∣ Q := by
    rw [shape]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _
  have op := SplitReturn.odd_base (Int.isCoprime_iff_gcd_eq_one.mpr co) hq
  have hp : P ≠ 0 := by omega
  obtain ⟨c,x,cs,hx,diff⟩ := plus_input hm om sf dd hu res
  have hv : (4*c)^2 = (Q:O m) := by
    rw [mul_pow,cs,shape]
    push_cast
    ring
  have p8 := odd8 op
  have odd : (2:F m) ∣ (P:F m)-1 := by
    have e : (2:ℤ) ∣ P-1 := by omega
    simpa only [map_sub,map_one,map_ofNat, Int.coe_castRingHom] using
      map_dvd (Int.castRingHom (F m)) e
  have ha : i hm ((P:F m)+4*x) = (P:O m)+(4*c)*(z m+bar hm (z m)) := by
    rw [map_add,map_mul,map_ofNat,hx,map_intCast]
    ring
  have hz : IsPrimitiveRoot ((z m)^2) m :=
    (z_prim hm).pow_of_coprime _ (Nat.coprime_two_left.mpr om)
  by_contra fail
  obtain ⟨d,y,py,_,sq,cop⟩ := SplitProduct.failure_fixed_nat
    (i hm) (inj hm) (bar hm) (inv hm) (fixed hm) co hp hd hq (by omega : 3<m)
    fail hv (inverse_z hm) hz ha
  exact exclude_norm hm om sf deg p8 (by push_cast; rfl) odd diff py sq cop


theorem positive_twice (hm : 3<m) (om : Odd m) (sf : Squarefree m)
    (deg : 4 ∣ m.totient) (co : P.gcd Q=1) (hd : 4*Q<P^2)
    (dd : D∣m) (hu : Odd u) (res : D%4=3)
    (shape : Q=16*(D:ℤ)*u^2) :
    Witness P Q (2*m) := by
  have hq : 4 ∣ Q := by
    rw [shape]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _
  have op := SplitReturn.odd_base (Int.isCoprime_iff_gcd_eq_one.mpr co) hq
  have hp : P ≠ 0 := by omega
  obtain ⟨c,x,cs,hx,diff⟩ := minus_input hm om sf dd hu res
  have hv : (4*c)^2 = -(Q:O m) := by
    rw [mul_pow,cs,shape]
    push_cast
    ring
  have p8 := odd8 op
  have odd : (2:F m) ∣ (P:F m)-1 := by
    have e : (2:ℤ) ∣ P-1 := by omega
    simpa only [map_sub,map_one,map_ofNat, Int.coe_castRingHom] using
      map_dvd (Int.castRingHom (F m)) e
  have ha : i hm ((P:F m)+4*x) = (P:O m)+(4*c)*(z m-bar hm (z m)) := by
    rw [map_add,map_mul,map_ofNat,hx,map_intCast]
    ring
  have hz : IsPrimitiveRoot (-((z m)^2)) (2*m) :=
    SplitProduct.even_prim om (z_prim hm)
  by_contra fail
  obtain ⟨d,y,py,_,sq,cop⟩ := SplitProduct.even_pos_fixed_nat
    (i hm) (inj hm) (bar hm) (inv hm) (fixed hm) co hp hd hq (by omega : 3<(2*m))
    fail hv (inverse_z hm) hz ha
  exact exclude_norm hm om sf deg p8 (by push_cast; rfl) odd diff py sq cop


theorem negative_odd (hm : 3<m) (om : Odd m) (sf : Squarefree m)
    (deg : 4 ∣ m.totient) (co : P.gcd Q=1) (hd : 4*Q<P^2)
    (dd : D∣m) (hu : Odd u) (res : D%4=3)
    (shape : Q=-16*(D:ℤ)*u^2)
    (ed : E∣m) (ht : Odd t) (delta : P^2-4*Q=(E:ℤ)*t^2) :
    Witness P Q m := by
  have hq : 4 ∣ Q := by
    rw [shape]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _
  have op := SplitReturn.odd_base (Int.isCoprime_iff_gcd_eq_one.mpr co) hq
  have hp : P ≠ 0 := by omega
  obtain ⟨c,x,cs,hx,diff⟩ := minus_input hm om sf dd hu res
  have hv : (4*c)^2 = (Q:O m) := by
    rw [mul_pow,cs,shape]
    push_cast
    ring
  have p8 := odd8 op
  have d8 : (8:ℤ) ∣ (P^2-4*Q)-1 := by omega
  obtain ⟨w,ws,odd⟩ := norm_center hm om sf ed ht delta (by omega)
  have dw : (i hm w)^2=(P:O m)^2-4*(Q:O m) := by
    rw [← map_pow,ws,map_intCast]; push_cast; rfl
  have ha : i hm (w+4*x) = i hm w+(4*c)*(z m-bar hm (z m)) := by
    rw [map_add,map_mul,map_ofNat,hx]
    ring
  have hz : IsPrimitiveRoot ((z m)^2) m :=
    (z_prim hm).pow_of_coprime _ (Nat.coprime_two_left.mpr om)
  by_contra fail
  obtain ⟨d,y,py,_,sq,cop⟩ := SplitProduct.neg_failure_fixed_nat
    (i hm) (inj hm) (bar hm) (inv hm) (fixed hm) co hp hd hq (by omega : 3<m)
    fail hv dw (inverse_z hm) hz ha
  exact exclude_norm hm om sf deg d8 ws odd diff py sq cop


theorem negative_twice (hm : 3<m) (om : Odd m) (sf : Squarefree m)
    (deg : 4 ∣ m.totient) (co : P.gcd Q=1) (hd : 4*Q<P^2)
    (dd : D∣m) (hu : Odd u) (res : D%4=1)
    (shape : Q=-16*(D:ℤ)*u^2)
    (ed : E∣m) (ht : Odd t) (delta : P^2-4*Q=(E:ℤ)*t^2) :
    Witness P Q (2*m) := by
  have hq : 4 ∣ Q := by
    rw [shape]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _
  have op := SplitReturn.odd_base (Int.isCoprime_iff_gcd_eq_one.mpr co) hq
  have hp : P ≠ 0 := by omega
  obtain ⟨c,x,cs,hx,diff⟩ := plus_input hm om sf dd hu res
  have hv : (4*c)^2 = -(Q:O m) := by
    rw [mul_pow,cs,shape]
    push_cast
    ring
  have p8 := odd8 op
  have d8 : (8:ℤ) ∣ (P^2-4*Q)-1 := by omega
  obtain ⟨w,ws,odd⟩ := norm_center hm om sf ed ht delta (by omega)
  have dw : (i hm w)^2=(P:O m)^2-4*(Q:O m) := by
    rw [← map_pow,ws,map_intCast]; push_cast; rfl
  have ha : i hm (w+4*x) = i hm w+(4*c)*(z m+bar hm (z m)) := by
    rw [map_add,map_mul,map_ofNat,hx]
    ring
  have hz : IsPrimitiveRoot (-((z m)^2)) (2*m) :=
    SplitProduct.even_prim om (z_prim hm)
  by_contra fail
  obtain ⟨d,y,py,_,sq,cop⟩ := SplitProduct.even_neg_fixed_nat
    (i hm) (inj hm) (bar hm) (inv hm) (fixed hm) co hp hd hq (by omega : 3<(2*m))
    fail hv dw (inverse_z hm) hz ha
  exact exclude_norm hm om sf deg d8 ws odd diff py sq cop

#print axioms positive_odd
#print axioms positive_twice
#print axioms negative_odd
#print axioms negative_twice
end FirstPrimes.NormSixteen
