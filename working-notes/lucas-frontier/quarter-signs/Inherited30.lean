import Permutation29
import Rigidity29

namespace Granville.Digit30
open Audit28 Audit27 LayerPrimitive OldBound Finset ExceptionAudit

variable {P Q S : ℤ} {n m : ℕ} {f h : ℕ → ℤ}

def Signed (P Q : ℤ) (f : ℕ → ℤ) : Prop :=
  ∀ j : ℕ, 0 < j → U P Q j = ∏ i ∈ j.divisors.erase 1, f i

lemma signed_exists (hp : Admissible P Q) (hn : 30<n) :
    ∃ f, Signed P Q f := by
  obtain ⟨a,b,_,hs,hq,_⟩ := RationalTriple.arch hp hn
  choose! k hk using (fun n => piece_int (n:=n) hp hs hq)
  refine ⟨k,?_⟩
  intro j hj
  apply Int.cast_injective (α:=ℂ)
  rw [sum_piece hp hj hs hq,Int.cast_prod]
  apply prod_congr rfl
  intro d hd
  obtain ⟨ne,hd⟩ := mem_erase.mp hd
  have := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hj
  exact (hk d (by omega)).symm

def earlier (f : ℕ → ℤ) (j : ℕ) : ℤ := ∏ i ∈ ds j, f i

lemma split_signed (s : Signed P Q f) {j : ℕ} (hj : 1<j) :
    U P Q j = f j * earlier f j := by
  rw [s j (by omega)]
  exact (mul_prod_erase _ _ (mem_erase.mpr ⟨hj.ne',Nat.mem_divisors.mpr
    ⟨dvd_refl j,by omega⟩⟩)).symm

lemma magnitude (hp : Admissible P Q) (hn : 1<n) (s : Signed P Q f) :
    (f n).natAbs = last P Q n := by
  apply (exact_last hp hn (f:=fun i => (f i).natAbs) ?_).symm
  intro j hj
  rw [s j hj]
  apply Nat.cast_injective (R:=ℝ)
  rw [← norm_int, Int.cast_prod, norm_prod,Nat.cast_prod]
  exact prod_congr rfl fun i _ => norm_int _

lemma before {i j : ℕ} (hi : i ∈ ds j) : 1 < i ∧ i < j := by
  obtain ⟨a,b⟩ := mem_erase.mp hi
  obtain ⟨c,d⟩ := mem_erase.mp b
  obtain ⟨e,g⟩ := Nat.mem_divisors.mp d
  have z := Nat.pos_of_dvd_of_pos e (Nat.pos_of_ne_zero g)
  exact ⟨by omega,lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero g) e) a⟩

lemma unitRaw (avoid : ∀ p, Nat.Prime p → p ∣ m → ∀ i, 0 < i → i < n → ¬(p:ℤ) ∣ U P Q i)
    (s : Signed P Q f) {j : ℕ} (le : j ≤ n) :
    IsCoprime (m:ℤ) (earlier f j) := by
  apply IsCoprime.prod_right
  intro i hi
  obtain ⟨big,lt⟩ := before hi
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro p pp pm bad
  apply avoid p pp pm i (by omega) (by omega)
  rw [split_signed s big]
  exact dvd_mul_of_dvd_left (cast_dvd.mp bad) _

/-- The signed inherited factor is constant throughout a coefficient class
at arbitrary precision supported on the primitive primes. -/
theorem transportRaw (avoid : ∀ p, Nat.Prime p → p ∣ m → ∀ i, 0 < i → i < n → ¬(p:ℤ) ∣ U P Q i)
    (s : Signed P Q f) (t : Signed P S h) (step : (m:ℤ) ∣ S-Q) :
    (m:ℤ) ∣ earlier h n - earlier f n := by
  have ind (j : ℕ) (le : j ≤ n) : (m:ℤ) ∣ earlier h j - earlier f j := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,earlier,earlier,Int.cast_prod,Int.cast_prod]
      apply prod_congr rfl
      intro i hi
      obtain ⟨big,lt⟩ := before hi
      have il := lt.le.trans le
      have a := congr_Q P Q S step i
      rw [split_signed s big, split_signed t big] at a
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      apply (unitRaw avoid s il).dvd_of_dvd_mul_left
      convert dvd_sub a (dvd_mul_of_dvd_right (ih i lt il) (h i)) using 1
      ring
  exact ind n le_rfl

lemma avoidAt (hp : Admissible P Q) (hn : 12<n)
    (hit : ∀ p, Nat.Prime p → p ∣ m → p ∣ payload P Q n) :
    ∀ p, Nat.Prime p → p ∣ m → ∀ i, 0 < i → i < n → ¬(p:ℤ) ∣ U P Q i := by
  intro p pp pm i i0 lt bad
  have law := (prime_profile hp hn (Nat.prime_def.mp pp) (hit p pp pm)).2.1
  exact Nat.not_dvd_of_pos_of_lt i0 lt ((law i).mp bad)

lemma unitEarlier (hp : Admissible P Q) (hn : 12<n) (hit : m ∣ payload P Q n)
    (s : Signed P Q f) {j : ℕ} (le : j ≤ n) :
    IsCoprime (m:ℤ) (earlier f j) :=
  unitRaw (avoidAt hp hn (fun _ _ d => dvd_trans d hit)) s le

theorem transport (hp : Admissible P Q) (hn : 12<n) (hit : m ∣ payload P Q n)
    (s : Signed P Q f) (t : Signed P S h) (step : (m:ℤ) ∣ S-Q) :
    (m:ℤ) ∣ earlier h n - earlier f n :=
  transportRaw (avoidAt hp hn (fun _ _ d => dvd_trans d hit)) s t step

#print axioms transportRaw
#print axioms signed_exists
#print axioms magnitude
#print axioms unitEarlier
#print axioms transport
end Granville.Digit30
