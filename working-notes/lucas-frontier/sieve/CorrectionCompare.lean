import CorrectionShift

/-! Turning a hypothetical zero target into equal local sums.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2] {N M A B S L R q H T z z' : ℕ}
  {u : ℕ → ℕ → ℕ}

theorem sameLocal (hu : ValidInverse N u) (hit : Meets N M (D K N u) 0) (good : Good N L)
    (an : N=A*S) (bn : N=B*T) (sub : S ∣ T) (da : H ∣ A) (db : H ∣ B) (dv : M ∣ H*S)
    (ca : A.Coprime S) (cb : B.Coprime T)
    (ha : 1<A) (hb : 1<B) (hs : 0<S)
    (za : A.Coprime z) (zb : B.Coprime z') (eq : z ≡ z' [MOD H]) :
    (∑ h ∈ N.divisors, localBit K L A z h) = ∑ h ∈ N.divisors, localBit K L B z' h := by
  have ht : 0<T := by
    have he : 0<N := by rw [an]; exact Nat.mul_pos (by omega) hs
    rw [bn] at he
    exact Nat.pos_of_mul_pos_left he
  obtain ⟨x,sx⟩ := sliceExists hu an ca ha hs za
  obtain ⟨y,sy⟩ := sliceExists hu bn cb hb ht zb
  rw [← sliceEval K hu sx good (an.symm ▸ dvd_mul_right _ _),
    ← sliceEval K hu sy good (bn.symm ▸ dvd_mul_right _ _)]
  apply meetCongr hit sx.1 sx.2.1 sy.1 sy.2.1
  apply Nat.ModEq.of_dvd dv
  apply (Nat.modEq_and_modEq_iff_modEq_mul (ca.of_dvd_left da)).mp
  refine ⟨sliceCancel sx sy da db eq, ?_⟩
  have dx := sx.2.2.1
  have dy := sy.2.2.1
  rw [an, Nat.mul_div_cancel_left _ (by omega)] at dx
  rw [bn, Nat.mul_div_cancel_left _ (by omega)] at dy
  exact (Nat.modEq_zero_iff_dvd.mpr dx).trans (Nat.modEq_zero_iff_dvd.mpr (sub.trans dy)).symm

theorem repeatNonzero (hu : ValidInverse N u) (good : Good N L)
    (an : N=L*R*S) (ca : (L*R).Coprime S) (hs : 0<S)
    (ol : Odd L) (or' : Odd R) (hl : 2<L) (rd : R ∣ L) (sf : Squarefree R)
    (prime : q.Prime) (dq : q ∣ R) (dv : M ∣ L*(R/q)*S) :
    ¬ Meets N M (D K N u) 0 := by
  intro hit
  have c := Nat.coprime_of_squarefree_mul (show Squarefree (R/q*q) by rwa [Nat.div_mul_cancel dq])
  obtain ⟨t,dt,qt⟩ := Nat.chineseRemainder c 0 (q/2)
  have qod := Nat.odd_iff.mp (Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr or').of_dvd_right dq))
  have qv : q ∣ 2*t+1 := by
    have eq := (qt.mul_left 2).add_right 1
    rw [show 2*(q/2)+1=q by omega] at eq
    exact (eq.dvd_iff (dvd_refl q)).mpr (dvd_refl _)
  have tv := Nat.modEq_zero_iff_dvd.mp dt
  have big : 1 < L*R := lt_of_lt_of_le (by omega : 1<L)
    (Nat.le_of_dvd (Nat.mul_pos ol.pos or'.pos) (dvd_mul_right _ _))
  have cz (i : ℕ) : (L*R).Coprime (1+L*i) := by
    have h : L.Coprime (1+L*i) := by rw [mul_comm]; exact (Nat.coprime_add_mul_right_right _ _ _).mpr (by simp)
    exact Nat.coprime_mul_iff_left.mpr ⟨h,h.of_dvd_left rd⟩
  have hd := Nat.mul_dvd_mul_left L (Nat.div_dvd_of_dvd dq)
  have eq (i : ℕ) : (∑ h ∈ N.divisors, localBit K L (L*R) (1+L*(t+i)) h) =
      ∑ h ∈ N.divisors, localBit K L (L*R) (1+L*i) h := by
    apply sameLocal hu hit good an an (dvd_refl S) hd hd dv ca ca big big hs (cz _) (cz _)
    rw [mul_add]
    simpa only [zero_add] using (((Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left L tv)).add_right (L*i)).add_left 1)
  have ht := repeatedChange K hl ol or' prime dq t hs tv qv
  dsimp only at ht
  rw [← an,eq 1,show t=t+0 from rfl,eq 0,CharTwo.add_self_eq_zero] at ht
  exact zero_ne_one ht

end FirstPrimes.Spacing
