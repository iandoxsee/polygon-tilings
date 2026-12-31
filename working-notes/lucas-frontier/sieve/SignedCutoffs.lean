import SignedModels
import ShapeUnique

/-! Explicit cutoff proofs for negative Q and for a second splitting
when Q is a positive square. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.SignedCutoffs
open SplitLucas PairModel SplitFamilies TargetEquivalence

variable {P Q v u : ℤ} {D₀ n : ℕ} {dbl : Bool}

theorem negative (neg : Q < 0) (four : 4 ∣ Q) (sixteen : ¬16 ∣ Q)
    (co : P.gcd Q = 1) (od : Odd D₀) (sf : Squarefree D₀) (ou : Odd u)
    (shape : -(Q*(P^2-4*Q)) = parameter D₀ dbl u)
    (lo : Beyond D₀ dbl n) : Witness P Q n := by
  obtain ⟨d,b,z,oz,odd,sq,_,eq,ready⟩ := NegData.shape neg four sixteen co
  obtain ⟨rfl,rfl⟩ := ShapeUnique.unique odd sq oz od sf ou (eq.symm.trans shape)
  by_contra fail
  exact impossible od sf lo (SignedModels.negative neg four co (large od lo) ready fail)

private theorem positive_square (pos : 0 < v) (four : 4 ∣ v) (sixteen : ¬16 ∣ v)
    (co : P.gcd v = 1) (big : 2*v < P)
    (od : Odd D₀) (sf : Squarefree D₀) (ou : Odd u)
    (shape : v*(P+2*v) = parameter D₀ dbl u)
    (hn : 3 < n) (lo : Beyond D₀ dbl (2*n)) : Witness P (v^2) n := by
  obtain ⟨d,b,z,oz,odd,sq,_,eq,ready⟩ := HighData.shape pos four sixteen co big
  obtain ⟨rfl,rfl⟩ := ShapeUnique.unique odd sq oz od sf ou (eq.symm.trans shape)
  by_contra fail
  exact impossible od sf lo (SignedModels.high pos big four co hn ready fail)

theorem square (pos : 0 < v) (four : 4 ∣ v) (sixteen : ¬16 ∣ v)
    (co : P.gcd v = 1) (big : 2*v < |P|)
    (od : Odd D₀) (sf : Squarefree D₀) (ou : Odd u)
    (shape : v*(|P|+2*v) = parameter D₀ dbl u)
    (hn : 3 < n) (lo : Beyond D₀ dbl (2*n)) : Witness P (v^2) n := by
  rcases le_or_gt 0 P with h|h
  · rw [abs_of_nonneg h] at big shape
    exact positive_square pos four sixteen co big od sf ou shape hn lo
  rw [abs_of_neg h] at big shape
  obtain ⟨q,pr,dis,rank,odd⟩ := positive_square pos four sixteen
    (P := -P) (by simpa using co) big od sf ou shape hn lo
  rw [neg_sq] at dis
  refine ⟨q,pr,dis,fun j => ?_,?_⟩
  · simpa only [minus,reflect_abs] using rank j
  · simpa only [minus,reflect_abs] using odd

#print axioms negative
#print axioms square
end FirstPrimes.SignedCutoffs
