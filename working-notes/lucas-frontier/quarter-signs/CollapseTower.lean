import MovingFace
namespace Granville
open LayerPrimitive
variable {P Q : ℤ} {t m l r : ℕ}

def collapseSupport (A B : ℤ) : ℤ := B*(A^2-4*B)*U A B 6

theorem collapseFactors (A B : ℤ) :
    collapseSupport A B = B*(A^2-4*B)*(A*(A^2-B)*(A^2-3*B)) := by
  norm_num [collapseSupport,U]
  left
  ring

/-- One accepted test prime for all samples supported on m. The field
    argument for the base m enters as the explicit obstruction hypothesis. -/
theorem collapseTower (hp : Admissible P Q) (pt : 0<t) (hm : 1<m)
    (supp : ∀ q, Nat.Prime q → q ∣ t → q ∣ m)
    (pr : Nat.Prime l) (off : ¬(l:ℤ) ∣ Q*(P^2-4*Q))
    (rp : Nat.Prime r) (miss : ¬ r ∣ m) (six : ¬ r ∣ 6)
    (rank : ∀ j, (l:ℤ) ∣ U P Q j → r ∣ j)
    (obstruction : ¬ HasWitness (V P Q t) (Q^t) m →
      (l:ℤ) ∣ collapseSupport (V P Q t) (Q^t)) :
    HasWitness P Q (t*m) := by
  rw [powerOdd hp pt hm supp]
  by_contra bad
  have h := obstruction bad
  have no : ¬r ∣ t := fun z => miss (supp r rp z)
  have pl : _root_.Prime (l:ℤ) := Nat.prime_iff_prime_int.mp pr
  obtain ⟨_,mul,ds⟩ := powerPair hp pt
  rw [collapseSupport,ds] at h
  rcases pl.dvd_or_dvd h with a|b
  · rcases pl.dvd_or_dvd a with c|d
    · exact off (dvd_mul_of_dvd_left (pl.dvd_of_dvd_pow c) _)
    rcases pl.dvd_or_dvd d with e|f
    · exact off (dvd_mul_of_dvd_right e _)
    exact no (rank _ (pl.dvd_of_dvd_pow f))
  · have a : (l:ℤ) ∣ U P Q (t*6) := by rw [mul]; exact dvd_mul_of_dvd_right b _
    exact (rp.dvd_mul.mp (rank _ a)).elim no six

#print axioms collapseFactors
#print axioms collapseTower
end Granville
