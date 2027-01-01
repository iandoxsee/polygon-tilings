import NeighborCover
namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m l q p w : ℕ} {s : List ℕ}

theorem coveredReturn (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (ret : ReturnAt P Q n q) (pr : Nat.Prime l) (odd : 2<l) (big : l+1<q)
    (cov : Covered n q l) (bad : ¬ HasWitness P Q n) :
    ∃ z : ZMod l, (oriented q:ZMod l) = z^2 := by
  let _ : Fact l.Prime := ⟨pr⟩
  obtain ⟨a,ea,ca,na⟩ := squarefreeList sf (by omega : 0<n)
  have qr := Nat.prime_def.mpr ret.1.1
  have b := ret.2.1
  have per := List.perm_cons_erase ((ca q).mpr ⟨ret.1.1,ret.1.2.1⟩)
  let s := a.erase q
  have cs : Complete n (q::s) := fun j => per.mem_iff.symm.trans (ca j)
  have en : n=1*LucasCube.rad (q::s) :=
    ea.trans (congrArg (1*·) (LucasCube.perm P Q per).1)
  obtain ⟨z,e⟩ := (oneSquare hp hn sf qr b en cs (per.nodup_iff.mp na)
    (t:=q) (.inr (.inl ret))).mp bad
  have c3 : Covered n q 3 := by
    obtain ⟨p,r,pn,ne,po,_⟩ := cov.1
    exact ⟨⟨p,r,pn,ne,po,.inl (by omega)⟩,⟨p,r,pn,ne,po,by omega⟩⟩
  obtain ⟨y,ny,hy⟩ := coveredSquare hp Nat.prime_three (by decide) qr (by omega) cs c3
  have one : (face P Q q 1 s:ZMod 3) = 1 := by
    rw [hy]
    exact (by decide : ∀ u : ZMod 3, u ≠ 0 → u^2=1) y ny
  have eq : oriented q * face P Q q 1 s = z^2 := by
    have rq : (q:ZMod 3)=1 ↔ q%3=1 := by
      rw [← Nat.cast_one (R:=ZMod 3),ZMod.natCast_eq_natCast_iff]; rfl
    unfold orient3 at e
    simp only [Int.cast_mul,Int.cast_natCast,one,mul_one,rq] at e
    unfold oriented
    split <;> rename_i h <;> simp [h] at e ⊢ <;> exact e
  obtain ⟨u,nu,hu⟩ := coveredSquare hp pr odd qr big cs cov
  have t := congrArg (fun x : ℤ => (x:ZMod l)) eq
  rw [Int.cast_mul,hu,Int.cast_pow] at t
  exact ⟨(z:ZMod l)/u,by rw [div_pow,eq_div_iff (pow_ne_zero _ nu),t]⟩

theorem neighborWitness (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (ret : ReturnAt P Q n q) (pr : Nat.Prime l) (odd : 2<l) (big : l+1<q)
    (cov : Covered n q l) (nonsq : ¬∃ z : ZMod l, (oriented q:ZMod l) = z^2) :
    HasWitness P Q n := by
  by_contra bad
  exact nonsq (coveredReturn hp hn sf ret pr odd big cov bad)

#print axioms coveredReturn
#print axioms neighborWitness
end Granville
