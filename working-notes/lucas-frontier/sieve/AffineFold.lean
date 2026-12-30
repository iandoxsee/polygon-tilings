import LiftChoice
import PerturbLift

namespace FirstPrimes.RoughLift

/-- Track both the slopes and their values. A fold reflects both rows
with the same sign. A zero slope is handled separately. -/
inductive Walk (L u t x : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
 | start : Walk L u t x L u (L*t) x
 | step {v s z a b c k : ℕ} : Walk L u t x v s a b → 1 ≤ k → 0 < z → z < s →
     ((v = 2*k*s + z ∧ a = 2*k*b + c) ∨ (2*k*s = v + z ∧ 2*k*b = a + c)) →
     Walk L u t x s z b c

def Det (v s a b D : ℕ) : Prop := v*b = s*a+D ∨ s*a = v*b+D

theorem detStep {v s z a b c k D : ℕ} (old : Det v s a b D)
    (h : (v = k*s + z ∧ a = k*b + c) ∨ (k*s = v+z ∧ k*b = a+c)) :
    Det s z b c D := by
  rcases h with ⟨rfl,rfl⟩|⟨h1,h2⟩
  · rcases old with e|e
    · exact .inr (by linarith only [e])
    · exact .inl (by linarith only [e])
  · have x := congrArg (· * b) h1
    have y := congrArg (· * s) h2
    rcases old with e|e
    · exact .inl (by linarith only [x,y,e])
    · exact .inr (by linarith only [x,y,e])

/-- A uniform bound for every offset, independent of the number of folds. -/
theorem drift {s z b c t D : ℕ} (pos : z<s) (det : Det s z b c D)
    (prev : s*t ≤ b+D) : z*t ≤ c+D := by
  have h := Nat.mul_le_mul_left z prev
  have h' := Nat.mul_le_mul_right D pos
  apply Nat.le_of_mul_le_mul_left _ (show 0<s by omega)
  rcases det with e|e <;> linarith only [e,h,h']

theorem Walk.data {L u t x v s a b M E : ℕ}
    (path : Walk L u t x v s a b)
    (big : 1 ≤ L) (hp : 0 < u) (lt : u<L)
    (init : x=u*t+E ∨ x+E=u*t)
    (base : t ≡ 1 [MOD M]) (stepM : M ∣ E) :
    TailReach L u v s ∧ (v=L ∨ ∃ w, TailReach L u w v) ∧ 0<s ∧ s<v ∧
    Det v s a b (L*E) ∧ v*t ≤ a+L*E ∧ s*t ≤ b+L*E ∧
    a ≡ v [MOD M] ∧ b ≡ s [MOD M] ∧
    (∀ R, R ∣ a → R ∣ b → R ∣ x) := by
  induction path with
  | start =>
    have h : E ≤ L*E := by simpa using Nat.mul_le_mul_right E big
    refine ⟨.start,.inl rfl,hp,lt,?_,by omega,by omega,?_,?_,fun _ _ z => z⟩
    · rcases init with e|e
      · exact .inl (by rw [e]; ring)
      · exact .inr (by rw [← Nat.mul_add,e]; ring)
    · simpa using base.mul_left L
    · have ut : u*t ≡ u [MOD M] := by simpa using base.mul_left u
      have em := Nat.modEq_zero_iff_dvd.mpr stepM
      rcases init with e|e
      · rw [e]; simpa using ut.add em
      · exact (em.add_left x).symm.trans (by simpa [e] using ut)
  | @step v s z a b c k _ hk hz hlt e ih =>
    obtain ⟨reach,_,_,_,det,_,prev,ha,hb,back⟩ := ih
    have newdet := detStep det e
    have hs := hb.mul_left (2*k)
    refine ⟨.step reach hk hz hlt (e.imp And.left And.left), .inr ⟨v,reach⟩, hz,hlt,
      newdet,prev,drift hlt newdet prev,hb,?_,?_⟩
    · rcases e with ⟨rfl,rfl⟩|⟨ev,ea⟩
      · exact Nat.ModEq.add_left_cancel hs ha
      · rw [ea,ev] at hs
        exact Nat.ModEq.add_left_cancel ha hs
    · intro R rb rc
      apply back R _ rb
      have rd := dvd_mul_of_dvd_right rb (2*k)
      rcases e with ⟨_,ea⟩|⟨_,ea⟩
      · rw [ea]; exact Nat.dvd_add rd rc
      · exact (Nat.dvd_add_iff_left rc).mpr (ea ▸ rd)

#print axioms Walk.data
end FirstPrimes.RoughLift
