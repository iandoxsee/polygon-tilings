import Split31
import Fork29

namespace Granville.Split31
open LayerPrimitive Audit27 Audit28 ExceptionAudit Rigidity29

variable {P Q : ℤ} {X Y n g a b : ℕ}

/-- No one primitive prime can support two large blocks. -/
theorem two_primes (hp : Admissible P Q) (hn : 30<n)
    (sep : Separated X Y (payload P Q n)) (prod : X*Y=last P Q n^4)
    (lo : n^4<X) (hi : n^4<Y) :
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p≠q ∧
      p ∣ payload P Q n ∧ q ∣ payload P Q n := by
  obtain ⟨a,b,d,e,ab,c,r,x,y⟩ := actual_split hp hn sep prod
  let g := n.gcd (last P Q n)
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have up : g^4 ≤ n^4 := Nat.pow_le_pow_left (Nat.le_of_dvd (by omega)
    (Nat.gcd_dvd_left ..)) _
  have key (u v : ℕ) (w : u ∣ g^4) (z : n^4 < u*v^4) : 1 < v := by
    have h := le_trans (Nat.le_of_dvd (pow_pos gp 4) w) up
    by_contra! no
    exact (not_le.mpr z) ((Nat.mul_le_mul_left u (Nat.pow_le_pow_left no 4)).trans
      (by simpa using h))
  obtain ⟨p,pp,l⟩ := Nat.exists_prime_and_dvd
    (show a≠1 from (key d a ⟨e,r.symm⟩ (x ▸ lo)).ne')
  obtain ⟨q,pq,k⟩ := Nat.exists_prime_and_dvd
    (show b≠1 from (key e b ⟨d,r.symm.trans (mul_comm ..)⟩ (y ▸ hi)).ne')
  rw [← ab]
  refine ⟨p,q,pp,pq,?_,dvd_mul_of_dvd_left l _,dvd_mul_of_dvd_right k _⟩
  rintro rfl
  exact pp.not_dvd_one (c.gcd_eq_one ▸ Nat.dvd_gcd l k)

theorem no_single (hp : Admissible P Q) (hn : 30<n)
    (sep : Separated X Y (payload P Q n)) (prod : X*Y=last P Q n^4)
    (lo : n^4<X) (hi : n^4<Y) {p : ℕ} (pr : Nat.Prime p) (k : ℕ) :
    payload P Q n ≠ p^k := by
  intro e
  obtain ⟨u,v,r,s,ne,i,j⟩ := two_primes hp hn sep prod lo hi
  rw [e] at i j
  have f := (Nat.prime_def.mp pr).2 u (r.dvd_of_dvd_pow i)
  have g := (Nat.prime_def.mp pr).2 v (s.dvd_of_dvd_pow j)
  exact ne ((f.resolve_left r.ne_one).trans (g.resolve_left s.ne_one).symm)

def Recovers (P Q : ℤ) (m : ℕ) :=
  8 * B P Q ^ 2 < (m:ℝ) ∧
    ∀ R S : ℤ, B R S ≤ B P Q → m ∣ (S*P^2-Q*R^2).natAbs → S*P^2=Q*R^2

/-- At a failure each of two coprime moduli separately identifies the
same coefficient ratio within the candidate's height. -/
theorem twice (hp : Admissible P Q) (hn : 30<n)
    (sep : Separated X Y (payload P Q n)) (prod : X*Y=last P Q n^4)
    (lo : (n:ℝ)^4 * (8*B P Q^2)^8 < X)
    (hi : (n:ℝ)^4 * (8*B P Q^2)^8 < Y)
    (bad : ¬HasWitness P Q n) :
    ∃ u v : ℕ, (u*v)^2 = payload P Q n ∧ u.Coprime v ∧
      Recovers P Q u ∧ Recovers P Q v := by
  obtain ⟨u,v,d,e,s,c,z,x,y⟩ := eighth hp hn sep prod bad
  let g := n.gcd (last P Q n)
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have up : g^4 ≤ n^4 := Nat.pow_le_pow_left (Nat.le_of_dvd (by omega)
    (Nat.gcd_dvd_left ..)) _
  have key (a b : ℕ) (w : a ∣ g^4)
      (z : (n:ℝ)^4*(8*B P Q^2)^8 < ↑(a*b^8)) : Recovers P Q b := by
    have h : (a:ℝ) ≤ (n:ℝ)^4 := by
      exact_mod_cast (le_trans (Nat.le_of_dvd (pow_pos gp 4) w) up)
    have f : 8*B P Q^2 < (b:ℝ) := by
      by_contra! no
      rw [Nat.cast_mul,Nat.cast_pow] at z
      exact (not_le.mpr z) (mul_le_mul h (pow_le_pow_left₀ (Nat.cast_nonneg b) no 8)
        (by positivity) (by positivity))
    exact ⟨f,recover hp f⟩
  exact ⟨u,v,s,c,key d u ⟨e,z.symm⟩ (x ▸ lo),key e v
    ⟨d,z.symm.trans (mul_comm ..)⟩ (y ▸ hi)⟩

#print axioms two_primes
#print axioms no_single
#print axioms twice
end Granville.Split31
