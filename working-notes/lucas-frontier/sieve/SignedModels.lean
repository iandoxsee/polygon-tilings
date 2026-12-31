import PairModel
import SignedCompatible
import NegCoeff
import HighCoeff

/-! Two applications of the same comparison. The order tested in the
second application is twice the index, even for odd indices.
Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace FirstPrimes.SignedModels
open LatticeTrace SplitLucas PairModel SplitFamilies
variable {P Q v : ℤ} {D₀ n : ℕ} {dbl : Bool}

theorem odd_center {F A : Type} [CommRing F] [CommRing A]
    (E : Extension F A) {w : F} {d : ℤ}
    (hw : (E.i w)^2=(d:A)) (odd : d%2=1) :
    w^2=1+2*((d/2:ℤ):F) := by
  have eq : w^2=(d:F) := E.inj (by rw [map_pow,hw,map_intCast])
  rw [eq]
  have h : d=1+2*(d/2) := by omega
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_one, Int.cast_ofNat] using congrArg (fun z : ℤ => (z:F)) h

theorem negative (neg : Q < 0) (hq : 4 ∣ Q) (co : P.gcd Q = 1)
    (hn : 3 < n) (ready : NegData.Ready P Q D₀ dbl)
    (fail : ¬ Witness P Q n) :
    Model n D₀ dbl (decide (D₀%4=1)) := by
  intro F A R _ _ _ _ _ _ _ E p D π inv fixed ext S t e M hS ht iS it om dd he de N
  obtain ⟨w,c,hw,bw,pw,hc,fc,row⟩ :=
    NegCoeff.radicals π E.bar hS ht iS it om dd he de ready N
  obtain ⟨w,rfl⟩ := (fixed w).mp bw
  have op := SplitReturn.odd_base (Int.isCoprime_iff_gcd_eq_one.mpr co) hq
  have os := NegData.odd_square (Int.odd_iff.mpr op)
  refine ⟨w,_,c,odd_center E hw (by omega),
    neg_compatible E D inv fixed ext co hq neg hn fail hw hc fc,?_⟩
  intro l j
  rw [mul_assoc,map_mul,pw,one_mul,row]

theorem high (pos : 0 < v) (big : 2*v<P) (hq : 4 ∣ v) (co : P.gcd v = 1)
    (hn : 3 < n) (ready : HighData.Ready P v D₀ dbl)
    (fail : ¬ Witness P (v^2) n) :
    Model (2*n) D₀ dbl (decide (D₀%4=3)) := by
  intro F A R _ _ _ _ _ _ _ E p D π inv fixed ext S t e M hS ht iS it om dd he de N
  obtain ⟨w,c,hw,bw,hc,fc,row⟩ :=
    HighCoeff.radicals π E.bar hS ht iS it om dd he de ready N
  obtain ⟨w,rfl⟩ := (fixed w).mp bw
  have op := SplitReturn.odd_base (Int.isCoprime_iff_gcd_eq_one.mpr co) hq
  exact ⟨w,_,c,odd_center E hw (by omega),
    high_compatible E D inv fixed ext pos big co hq hn fail hw hc fc,row⟩

#print axioms negative
#print axioms high
end FirstPrimes.SignedModels
