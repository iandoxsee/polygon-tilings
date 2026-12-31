import SplitDegree
import LargeTwo
import OddSize

/-! Both independent frequency tests together give a bound on n.
No Lucas-to-trace implication is assumed globally or declared as an axiom.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SplitCutoff
open FourierFilter LargeTwo SplitDegree Finset

variable {K : Type*} [Field K] [CharP K 2]
variable {a N D D₀ E M : ℕ} [NeZero N]

/-- The finite field statement after summing and descending the traces.
The zero extension b is explicit, so no condition is placed on its Fourier
coefficients at nonunit frequencies. -/
def OddTest (K : Type*) [Field K] (N D : ℕ) [NeZero N] : Prop :=
  ∃ (z w : K) (r k : ℕ) (b : ZMod N → K),
    IsPrimitiveRoot z N ∧ IsPrimitiveRoot w D ∧ (r=2 ∨ r=4) ∧
    (∀ y, IsUnit y → b y = response D r k (ch z y)) ∧
    (∀ y, ¬IsUnit y → b y = 0) ∧
    ∀ j l, IsUnit j → IsUnit l → fourier z b j = fourier z b l

/-- Before summing lifts, including the separate test for pure powers of two. -/
def TwoTest (K : Type*) [Field K] (N M E : ℕ) : Prop :=
  if N = 1 then
    ∃ C : K, ∀ k, Odd k → k < E → g M E K k + g M E K (third E k) = C
  else
    ∃ C : K, ∀ k, Odd k → k < E →
      ∑ t ∈ primitiveRoots M K,
        t^(M/N) * (t^k/(1+t^E) + (t^2)^k/(1+(t^2)^E)) = C

theorem first_bound (odd : Odd N) (hn : 1 < N) (hd : 0 < D)
    (cop : Nat.Coprime N D) (test : OddTest K N D) :
    N.totient ≤ 8 * 2^(repeated N).card * ∑ d ∈ D.divisors, d := by
  obtain ⟨_,_,r,k,b,hz,hw,hr,val,supp,eq⟩ := test
  exact degree_eight hz hw hn odd hd cop r k hr b val supp eq

theorem cutoff {t : K} (odd : Odd N) (hd₀ : 0 < D₀) (d : D ∣ D₀)
    (cop : Nat.Coprime N D) (hz : IsPrimitiveRoot t M) (oddM : Odd M)
    (ml : 1 < N → M = N*D) (ms : N = 1 → 3 ∣ M ∧ M ≤ 3*D₀)
    {b : ℕ} (ep : E=2^b) (scale : 3 ≤ a → 2^a ≤ 2*E)
    (first : 1 < N → OddTest K N D)
    (second : 3 ≤ a → TwoTest K N M E) :
    2^a*N < 4*D₀*(8*∑ d ∈ D₀.divisors, d)^4 := by
  apply OddSize.index_bound odd hd₀ d
  · intro hn
    exact first_bound odd hn (Nat.pos_of_dvd_of_pos d hd₀) cop (first hn)
  · intro hn
    have div : N ∣ M := by rw [ml hn]; exact dvd_mul_right _ _
    have upper : M ≤ N*D₀ := by rw [ml hn]; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hd₀ d)
    refine LargeTwo.large hz oddM div upper ep scale ?_ hn
    intro h _
    simpa only [TwoTest, if_neg hn.ne'] using second h
  · intro hn
    refine LargeTwo.small hz oddM (ms hn).1 (ms hn).2 ep scale ?_ hn
    intro h _
    simpa only [TwoTest, if_pos hn] using second h

#print axioms first_bound
#print axioms cutoff
end FirstPrimes.SplitCutoff
