import FirstPrimes.PrimeParity

/-! Tripling a dyadic witness makes the sum even. -/
namespace FirstPrimes.TripleParity
open FirstPrimes.PrimeParity Finset

private theorem shifts {p : ℕ} (hp : 0 < p) (D t : ℕ) :
    S p (p+D) t = tri t + S p D t := by
  unfold S tri
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_add, mul_comm j p, Nat.mul_add_div hp]

private theorem even_heights {p z D x t K δ r : ℕ}
    (hp : 0 < p) (hz : z % 2 = 1) (hx : 0 < x)
    (sign : (δ = 0 ∧ 0 < r) ∨ (δ = 1 ∧ r = 0))
    (he : p + δ = z*D+r) (hr : r < x)
    (tk : t*x < p) (kt : p < (t+1)*x)
    (kl : K*x < D) (ku : D ≤ (K+1)*x)
    (even : K%2 = 0 ∨ (t+δ) % 2 = 0) :
    S p (p+D) t % 2 = (tri t + tri K) % 2 := by
  rw [shifts hp]
  have g := heights hp (by omega : 0 < z) hx (by omega : δ ≤ 1)
      sign he hr tk kt kl ku
  have right : K*(t+δ) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases even with e|e <;> simp [e]
  rw [← g, Nat.add_mod, Nat.mul_mod z, hz, one_mul] at right
  omega

set_option maxHeartbeats 1600000 in
theorem triple_zero {p D h δ r : ℕ}
    (_hp : p % 6 = 1 ∨ p % 6 = 5) (hh : h % 2 = 1)
    (_hd : D ≠ 0)
    (sig : (δ = 0 ∧ r = 1) ∨ (δ = 1 ∧ r = 0))
    (e : p+δ = 3*(D*h)+r)
    (cases : (D = 2 ∧ D*h % 4 = 2) ∨ (D = 4 ∧ D*h % 8 = 4) ∨
      ((D % 24 = 8 ∨ D % 24 = 16) ∧ D*h % 8 = 0)) :
    J p (p+3*D) % 2 = 0 := by
  have he : p+δ = h*(3*D)+r := by rw [e];ring
  have sg : δ = 0 ∧ 0 < r ∨ δ = 1 ∧ r = 0 := by omega
  have h2 := even_heights (x:=2) (t:=p/2) (K:=(3*D-1)/2)
    (by omega : 0 < p) (by omega : h % 2 = 1) (by decide) sg he
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h6 := even_heights (x:=6) (t:=p/6) (K:=(3*D-1)/6)
    (by omega : 0 < p) (by omega : h % 2 = 1) (by decide) sg he
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a := split p (p+3*D)
  have b := tri_parity (p/2)
  have c := tri_parity (p/6)
  have d := tri_parity ((3*D-1)/2)
  have f := tri_parity ((3*D-1)/6)
  have length : p/2 = p/6 + D*h := by omega
  have x : tri (p/2) % 2 = (tri (p/6) + D*h/2) % 2 := by
    have ev : D*h % 2 = 0 := by omega
    clear h2 h6 d f sig cases e he _hp sg a hh _hd
    omega
  have y : (tri ((3*D-1)/2) + tri ((3*D-1)/6) + D*h/2) % 2 = 0 := by
    clear x h2 h6 b c a sig e he _hp sg hh length
    rcases cases with ⟨e1,e2⟩|⟨e1,e2⟩|⟨e1,e2⟩ <;> omega
  clear b c d f cases he sig sg
  omega

theorem witnesses (p : ℕ) (hp : p % 6 = 1 ∨ p % 6 = 5) (big : 5 ≤ p) :
    ∃ D : ℕ, D%2 = 0 ∧ p.Coprime D ∧ J p (p+D) % 2 = 1 ∧ J p (p+3*D) % 2 = 0 := by
  obtain ⟨j,h,hh,e⟩ := decomposition (by omega : (p+1)/6 ≠ 0)
  have co : p.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  refine ⟨2^(j+1),by rw [pow_succ];omega,
    co.pow_right _,?_⟩
  rcases hp with h1|h1
  · exact ⟨signparity (δ:=0) (r:=1) (.inl h1) hh (pow_ne_zero _ (by decide))
      (.inl ⟨rfl,rfl⟩) (by omega) (parity24 j h hh),
      triple_zero (δ:=0) (r:=1) (.inl h1) hh (pow_ne_zero _ (by decide))
      (.inl ⟨rfl,rfl⟩) (by omega) (parity24 j h hh)⟩
  · exact ⟨signparity (δ:=1) (r:=0) (.inr h1) hh (pow_ne_zero _ (by decide))
      (.inr ⟨rfl,rfl⟩) (by omega) (parity24 j h hh),
      triple_zero (δ:=1) (r:=0) (.inr h1) hh (pow_ne_zero _ (by decide))
      (.inr ⟨rfl,rfl⟩) (by omega) (parity24 j h hh)⟩

end FirstPrimes.TripleParity
