import TwoPlaceNorm

namespace Granville.RecursiveNorm
open Granville.TwoPlaceNorm

/-- The comparison identifies only the half modulo global torsion.
    At the last step no comparison is assumed. -/
theorem descend {G L V : Type*} [AddCommGroup G] [AddCommGroup L] [AddCommGroup V]
    (loc : G →+ L) (test : L →+ V) (allowed : AddSubgroup L)
    (global : ∀ a, test (loc a) = 0)
    (divide : ∀ a, loc a ∈ allowed → ∃ y, y+y=a)
    (recover : ∀ u : L, u+u=0 → test u=0 → ∃ z, loc z=u)
    (w : L) (hw : w ∈ allowed)
    (interior : ∀ k : ℕ, test ((2^(k+1) : ℕ) • w) = 0)
    (n : ℕ) (a : G) (ha : loc a = (2^n : ℕ) • w) :
    ∃ u : L, u+u=0 ∧ test (w+u)=0 := by
  induction n generalizing a with
  | zero =>
    refine ⟨0,add_zero _,?_⟩
    rw [pow_zero,one_smul] at ha
    rw [add_zero,← ha,global]
  | succ n ih =>
    have mem : loc a ∈ allowed := ha.symm ▸ allowed.nsmul_mem hw _
    obtain ⟨y,hy⟩ := divide a mem
    let v := (2^n : ℕ) • w
    have double : (loc y - v)+(loc y - v)=0 := by
      rw [sub_add_sub_comm,← map_add,hy,ha,pow_succ',mul_smul,two_smul, sub_self]
    cases n with
    | zero =>
      refine ⟨loc y-v, double, ?_⟩
      dsimp [v]
      rw [one_smul,add_sub_cancel,global]
    | succ k =>
      obtain ⟨z,hz⟩ := recover _ double (by rw [map_sub,global,interior,sub_self])
      apply ih (y-z)
      rw [map_sub,hz,sub_sub_cancel]

/-- A terminal obstruction at any depth, with no uniqueness
    or globality assumed for the last designated half. -/
theorem obstruction {G L V : Type*} [AddCommGroup G] [AddCommGroup L] [AddCommGroup V]
    (loc : G →+ L) (test : L →+ V) (allowed : AddSubgroup L)
    (global : ∀ a, test (loc a) = 0)
    (divide : ∀ a, loc a ∈ allowed → ∃ y, y+y=a)
    (recover : ∀ u : L, u+u=0 → test u=0 → ∃ z, loc z=u)
    (w : L) (hw : w ∈ allowed)
    (interior : ∀ k : ℕ, test ((2^(k+1) : ℕ) • w) = 0)
    (last : ∀ u : L, u+u=0 → test (w+u) ≠ 0)
    (n : ℕ) (a : G) : loc a ≠ (2^n : ℕ) • w := by
  intro ha
  obtain ⟨u,h,e⟩ := descend loc test allowed global divide recover w hw interior n a ha
  exact last u h e

/-- Sum of the two homogeneous equations detects both coordinates. -/
theorem recoverBits : ∀ r t s a b c x y : F,
    ((r+a)*(s+c)+(r+a)*(t+b)+(t+b)*(s+c)=1) →
    act r t s x y = (0,0) → act a b c x y = (0,0) → (x,y)=(0,0) := by
  intro r t s a b c x y h h₁ h₂
  apply invertible (r+a) (s+c) (t+b) h
  have lin : act (r+a) (t+b) (s+c) x y = act r t s x y + act a b c x y := by
    ext <;> simp [act] <;> ring
  rw [lin,h₁,h₂]
  simp

#print axioms descend
#print axioms obstruction
#print axioms recoverBits
end Granville.RecursiveNorm
