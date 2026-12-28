import FirstPrimes.QuarterPeriod
import Mathlib.Data.Nat.ChineseRemainder

namespace FirstPrimes.QuarterCRT

variable {k : ℕ} {x y : ℤ}

theorem local_choice (p : ℕ) (hp : 2 < p) (e : p=3 → x ≡ y [ZMOD 3]) :
    ∃ a : ℕ, ¬ (p:ℤ) ∣ a ∧ ¬ (p:ℤ) ∣ x*a+1 ∧ ¬ (p:ℤ) ∣ y*a+1 := by
  have aux {u v : ℤ} (a : (p:ℤ) ∣ u+1) (b : (p:ℤ) ∣ -v+1)
      (g : p=3 → u ≡ v [ZMOD 3]) :
      ¬ (p:ℤ) ∣ u*2+1 ∧ ¬ (p:ℤ) ∣ v*2+1 := by
    have n1 : ¬ (p:ℤ) ∣ 1 := fun d => by have := Int.le_of_dvd (by decide : (0:ℤ)<1) d;omega
    have n3 : ¬ (p:ℤ) ∣ 3 := by
      intro d
      have := Int.le_of_dvd (by decide : (0:ℤ)<3) d
      have eq := Int.modEq_iff_dvd.mp (g (by omega))
      have z : (p:ℤ) ∣ v-u := by rwa [show (p:ℤ)=3 by omega]
      have h := dvd_add (dvd_add a b) z
      rw [show u+1+(-v+1)+(v-u)=2 by ring] at h
      have := Int.le_of_dvd (by decide : (0:ℤ)<2) h;omega
    constructor
    · intro d;apply n1
      convert dvd_sub (dvd_mul_of_dvd_left a 2) d using 1;ring
    · intro d;apply n3
      convert dvd_add (dvd_mul_of_dvd_left b 2) d using 1;ring
  by_cases a : ¬ (p:ℤ) ∣ x+1 ∧ ¬ (p:ℤ) ∣ y+1
  · refine ⟨1,?_,by simpa using a⟩
    intro d;have := Int.le_of_dvd (by decide : (0:ℤ)<1) (by simpa using d : (p:ℤ) ∣ 1);omega
  by_cases b : ¬ (p:ℤ) ∣ -x+1 ∧ ¬ (p:ℤ) ∣ -y+1
  · have t : (↑(p-1:ℕ):ℤ) ≡ -1 [ZMOD (p:ℤ)] := by
      rw [Int.modEq_iff_dvd];exact ⟨-1,by omega⟩
    have g (u : ℤ) (h : ¬ (p:ℤ) ∣ -u+1) : ¬ (p:ℤ) ∣ u*↑(p-1:ℕ)+1 := by
      intro d
      have m := (t.mul_left u).add_right 1
      exact h (by simpa using (ResidueMoves.div_iff (dvd_refl _) m).mp d)
    refine ⟨p-1,fun d => ?_,g x b.1,g y b.2⟩
    have := Int.le_of_dvd (by omega : (0:ℤ)<↑(p-1:ℕ)) d;omega
  refine ⟨2,?_,?_⟩
  · intro d;have := Int.le_of_dvd (by decide : (0:ℤ)<2) (by simpa using d : (p:ℤ) ∣ 2);omega
  push Not at a b
  have bad (u : ℤ) (h : (p:ℤ) ∣ u+1) : ¬ (p:ℤ) ∣ -u+1 := by
    intro t
    have d := dvd_add h t
    rw [show u+1+(-u+1)=2 by ring] at d
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) d;omega
  push_cast
  by_cases h : (p:ℤ) ∣ x+1
  · exact aux h (b (bad x h)) e
  have d := a h
  have j : (p:ℤ) ∣ -x+1 := by by_contra f; exact bad y d (b f)
  exact (aux d j fun he => (e he).symm).symm

theorem choose_scale (hk : 0 < k) (o : Odd k)
    (e : 3 ∣ k → x ≡ y [ZMOD 3]) :
    ∃ a : ℕ, a.Coprime k ∧ (x*a+1).natAbs.Coprime k ∧ (y*a+1).natAbs.Coprime k := by
  have data (p : ℕ) (hp : p ∈ k.primeFactors) :
      ∃ a : ℕ, ¬ (p:ℤ) ∣ a ∧ ¬ (p:ℤ) ∣ x*a+1 ∧ ¬ (p:ℤ) ∣ y*a+1 := by
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp hp
    apply local_choice
    · have v := Nat.odd_iff.mp (Odd.of_dvd_nat o d)
      have := pp.two_le
      omega
    · rintro rfl;exact e d
  choose! a ha using data
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset a id k.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.ne_zero)
    (fun _ hp _ hq ne => (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).mpr ne)
  have g (f : ℤ → ℤ) (m : ∀ (p : ℕ) (b c : ℤ), b ≡ c [ZMOD (p:ℤ)] →
        f b ≡ f c [ZMOD (p:ℤ)]) (h : ∀ p ∈ k.primeFactors, ¬ (p:ℤ) ∣ f (a p)) :
      (f u).natAbs.Coprime k := by
    by_contra bad
    obtain ⟨p,hp,d,w⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have pm := Nat.mem_primeFactors.mpr ⟨hp,w,hk.ne'⟩
    have b : (u:ℤ) ≡ a p [ZMOD (p:ℤ)] := by exact_mod_cast (hu p pm : u ≡ a p [MOD p])
    exact h p pm ((ResidueMoves.div_iff (dvd_refl p) (m p _ _ b)).mp (Int.natCast_dvd.mpr d))
  exact ⟨u,by simpa using g id (fun _ _ _ z => z) (fun p h => (ha p h).1),
    g (fun a => x*a+1) (fun _ _ _ z => (z.mul_left x).add_right 1) (fun p h => (ha p h).2.1),
    g (fun a => y*a+1) (fun _ _ _ z => (z.mul_left y).add_right 1) (fun p h => (ha p h).2.2)⟩

end FirstPrimes.QuarterCRT
