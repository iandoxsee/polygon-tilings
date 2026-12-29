import NormalRoot
import NormalHeight

/-! Canonical statements starting with an integral power series F.
No existence, coefficient recurrence or determinant hypotheses are required. -/
namespace FirstPrimes.Normal
open PowerSeries
noncomputable section

theorem canonical_valuation (F : Integral) (hu : coeff 0 F = 1) (p q : ℕ) (hq : 0 < q)
    (r : ℕ) [Fact r.Prime] (hd : r ∣ q) (hc : ¬(r:ℤ) ∣ (p:ℤ)*coeff 1 F) (s k : ℕ) :
    let f := rationalPower F p q
    (block f s k).det ≠ 0 ∧
    padicValRat r (block f s k).det =
      -((s:ℤ)*k*padicValRat r (q:ℚ)) -
        ∑ i : Fin k, padicValRat r (factorialRatio s i) :=
  exact_valuation F _ p q hu (root_zero _ _) (rationalPower_pow F p q hu hq) hq hd hc s k

theorem canonical_square (F : Integral) (hu : coeff 0 F = 1)
    (odd : Odd (coeff 1 F)) (s k : ℕ) :
    let f := rationalPower F 1 2
    (block f s k).det ≠ 0 ∧
    padicValRat 2 (block f s k).det =
      -((s:ℤ)*k) - ∑ i : Fin k, padicValRat 2 (factorialRatio s i) :=
  square_valuation F _ hu (root_zero _ _)
    (by simpa [rationalPower] using rationalPower_pow F 1 2 hu (by decide)) odd s k

/-- A reusable package of finite coefficient statements. Degree bounds
are by construction, exact contact includes the first missed term, and
the same multiplier clears both polynomials. -/
def PairData (f : Series) (a b E : ℕ) : Prop :=
  (A f a b).natDegree ≤ a ∧ (B f a b).natDegree ≤ b ∧ (B f a b).coeff 0 ≠ 0 ∧
  (∀ N, a+b+1 ≤ N →
    (∀ i < a+b+1, (A f a b - B f a b * G f N).coeff i = 0) ∧
    (A f a b - B f a b * G f N).coeff (a+b+1) ≠ 0) ∧
  ∀ i, Whole ((E:ℚ)^(a*b+max a b) * (A f a b).coeff i) ∧
       Whole ((E:ℚ)^(a*b+max a b) * (B f a b).coeff i)

theorem pair_data (f : Series) (h : NormalTable f) (E : ℕ) (hn : 0 < E)
    (clear : Clear E f) (a b : ℕ) : PairData f a b E :=
  ⟨A_degree _ _ _, B_degree _ _ _,(exact_order f h a b (a+b+1) le_rfl).1,
    fun N hN => (exact_order f h a b N hN).2,common_multiplier hn clear a b⟩

theorem canonical_pairs (F : Integral) (hu : coeff 0 F = 1) (p q : ℕ) (hq : 0 < q)
    (r : ℕ) [Fact r.Prime] (hd : r ∣ q) (hc : ¬(r:ℤ) ∣ (p:ℤ)*coeff 1 F) (a b : ℕ) :
    PairData (rationalPower F p q) a b (q^2) :=
  pair_data _ (fun s k => (canonical_valuation F hu p q hq r hd hc s k).1)
    _ (pow_pos hq 2) (clear_root _ _ _ _ (root_zero _ _) (rationalPower_pow F p q hu hq)) a b

theorem canonical_square_pairs (F : Integral) (hu : coeff 0 F = 1)
    (odd : Odd (coeff 1 F)) (a b : ℕ) :
    PairData (rationalPower F 1 2) a b 4 :=
  pair_data _ (fun s k => (canonical_square F hu odd s k).1)
    _ (by decide) (clear_root _ _ _ _ (root_zero _ _)
      (rationalPower_pow F 1 2 hu (by decide))) a b

theorem canonical_adjacent {K : Type*} [Field K] [CharZero K]
    (F : Integral) (hu : coeff 0 F = 1) (p q : ℕ) (hq : 0 < q)
    (r : ℕ) [Fact r.Prime] (hd : r ∣ q) (hc : ¬(r:ℤ) ∣ (p:ℤ)*coeff 1 F)
    (a b : ℕ) (x y : K) (hx : x ≠ 0) :
    let f := rationalPower F p q
    ¬ ((A f (a+1) (b+1)).eval₂ (Rat.castHom K) x =
      y * (B f (a+1) (b+1)).eval₂ (Rat.castHom K) x ∧
       (A f a b).eval₂ (Rat.castHom K) x = y * (B f a b).eval₂ (Rat.castHom K) x) :=
  fun h => adjacent _ (fun s k => (canonical_valuation F hu p q hq r hd hc s k).1)
    a b x y hx h.1 h.2

end
end FirstPrimes.Normal
#print axioms FirstPrimes.Normal.canonical_valuation
#print axioms FirstPrimes.Normal.canonical_square
#print axioms FirstPrimes.Normal.canonical_pairs
#print axioms FirstPrimes.Normal.canonical_square_pairs
#print axioms FirstPrimes.Normal.canonical_adjacent
