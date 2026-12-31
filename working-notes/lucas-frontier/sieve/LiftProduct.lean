import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.ZMod.Basic

/-! Primitive-root sums in §5 of split-four.md. Coprimality gives
unique multiplicative coordinates. The existence of a primitive root
ensures the full totient cardinality, in any characteristic.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.LiftProduct

open Finset

variable {K : Type*} [Field K] {N D : ℕ} {z : K}

/-- Primitive roots of coprime orders have unique products. -/
theorem mul_inj (hn : 0 < N) (hd : 0 < D) (cop : N.Coprime D) :
    Set.InjOn (fun t : K × K => t.1 * t.2)
      ↑(primitiveRoots N K ×ˢ primitiveRoots D K) := by
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv h
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  have px := (mem_primitiveRoots hn).mp hx
  have py := (mem_primitiveRoots hd).mp hy
  have pu := (mem_primitiveRoots hn).mp hu
  have pv := (mem_primitiveRoots hd).mp hv
  change x*y = u*v at h
  have hN : (x/u)^N = 1 := by rw [div_pow,px.pow_eq_one,pu.pow_eq_one,div_one]
  have hD : (x/u)^D = 1 := by
    have e := congrArg (fun t : K => t^D) h
    dsimp only at e
    rw [mul_pow,mul_pow,py.pow_eq_one,pv.pow_eq_one,mul_one,mul_one] at e
    rw [div_pow,e,div_self (pow_ne_zero _ (pu.ne_zero hn.ne'))]
  have hdiv := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hN) (orderOf_dvd_of_pow_eq_one hD)
  rw [cop.gcd_eq_one] at hdiv
  have he : x/u = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdiv)
  have xu : x = u := (div_eq_iff (pu.ne_zero hn.ne')).mp he |>.trans (one_mul _)
  rw [xu] at h
  exact Prod.ext xu (mul_left_cancel₀ (pu.ne_zero hn.ne') h)

/-- Split a sum over the primitive ND-th roots by the primitive N-th and
D-th roots separately. This includes N = 1 and D = 1. -/
theorem decompose (hz : IsPrimitiveRoot z (N*D)) (hn : 0 < N) (hd : 0 < D)
    (cop : N.Coprime D) (F : K → K) :
    (∑ t ∈ primitiveRoots (N*D) K, F t) =
      ∑ x ∈ primitiveRoots N K, ∑ y ∈ primitiveRoots D K, F (x*y) := by
  classical
  have ht := Nat.mul_pos hn hd
  have hx : IsPrimitiveRoot (z^D) N := hz.pow ht (Nat.mul_comm _ _)
  have hy : IsPrimitiveRoot (z^N) D := hz.pow ht rfl
  let M := fun t : K × K => t.1*t.2
  have inj := mul_inj (K := K) hn hd cop
  have eq : (primitiveRoots N K ×ˢ primitiveRoots D K).image M =
      primitiveRoots (N*D) K := by
    apply eq_of_subset_of_card_le
    · intro t h
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      have pa := (mem_primitiveRoots hn).mp ha
      have pb := (mem_primitiveRoots hd).mp hb
      rw [mem_primitiveRoots ht, IsPrimitiveRoot.iff_orderOf]
      change orderOf (a*b) = N*D
      have hc : (orderOf a).Coprime (orderOf b) := by
        rw [← pa.eq_orderOf,← pb.eq_orderOf]
        exact cop
      rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime hc,
        ← pa.eq_orderOf,← pb.eq_orderOf]
    · rw [card_image_iff.mpr inj,card_product,hx.card_primitiveRoots,
        hy.card_primitiveRoots,hz.card_primitiveRoots,Nat.totient_mul cop]
  rw [← eq,sum_image inj,sum_product]

/-- Index primitive roots by the units modulo N, inserting zero for each
nonunit so that the sum is over all of ZMod N. -/
theorem indexed (hz : IsPrimitiveRoot z N) [NeZero N] (F : K → K) :
    (∑ t ∈ primitiveRoots N K, F t) =
      ∑ i : ZMod N, if IsUnit i then F (z^i.val) else 0 := by
  classical
  symm
  rw [← sum_filter]
  refine sum_bij (fun i _ => z^i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have hu := (mem_filter.mp hi).2
    rw [mem_primitiveRoots (NeZero.pos N),hz.pow_iff_coprime (NeZero.pos N),
      ← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact hu
  · intro i _ j _ h
    exact ZMod.val_injective N (hz.pow_inj i.val_lt j.val_lt h)
  · intro x hx
    rw [mem_primitiveRoots (NeZero.pos N),hz.isPrimitiveRoot_iff] at hx
    obtain ⟨a,ha,hc,rfl⟩ := hx
    exact ⟨(a : ZMod N),mem_filter.mpr ⟨mem_univ _,(ZMod.isUnit_iff_coprime a N).mpr hc⟩,
      congrArg (fun i : ℕ => z^i) (ZMod.val_natCast_of_lt ha)⟩

#print axioms mul_inj
#print axioms decompose
#print axioms indexed

end FirstPrimes.LiftProduct
