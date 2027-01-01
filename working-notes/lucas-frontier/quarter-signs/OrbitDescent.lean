import MinusRank

namespace Granville.OrbitDescent
variable {A B V : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup V]

/-- If the products in the two branch orbits multiply to a square,
    the relative projector loses no pairwise Kummer information. -/
theorem relativePair (two : ∀ a : A, a+a = 0) (N : A →+ A)
    (L : A →+ B) (usable : ∀ a, N a = 0 → L a = 0 → a = 0)
    (u v x y : A) (total : u+v = 0)
    (hx : N x = u ∨ N x = v) (hy : N y = u ∨ N y = v)
    (same : L x = L y) : x = y := by
  have eq : u = v := add_right_cancel (total.trans (two v).symm)
  rw [eq, or_self] at hx hy
  exact sub_eq_zero.mp (usable _ (by rw [map_sub,hx,hy,sub_self])
    (by rw [map_sub,same,sub_self]))

/-- Norm descends divisibility by two through an odd extension. -/
theorem normHalf (f : A →+ B) (g : B →+ A) {h : ℕ} (odd : Odd h)
    (norm : ∀ a, g (f a) = h • a)
    {a : A} {b : B} (eq : b+b = f a) : ∃ c, c+c = a := by
  obtain ⟨m,hm⟩ := odd
  refine ⟨g b - m • a, ?_⟩
  have e := congrArg g eq
  rw [map_add,norm,hm,add_smul,one_smul,mul_smul,two_smul] at e
  rw [sub_add_sub_comm, e]
  abel

/-- Repeated global halving follows the unique local halves. The last
    obstruction inspects only one local residue, at any starting depth. -/
theorem allDepths (f : A →+ B) (unique : Function.Injective (fun x : B => x+x))
    (formal : AddSubgroup B)
    (divide : ∀ a, f a ∈ formal → ∃ c, c+c = a)
    (z : B) (hz : z ∈ formal)
    (stop : ∀ a, f a + f a ≠ z) (n : ℕ) :
    ∀ a, f a ≠ (2^n : ℕ) • z := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, one_smul] at ha
    obtain ⟨c,hc⟩ := divide a (ha.symm ▸ hz)
    exact stop c (by rw [←map_add,hc,ha])
  | succ n ih =>
    intro a ha
    have mem := formal.nsmul_mem hz (2^(n+1))
    obtain ⟨c,hc⟩ := divide a (ha.symm ▸ mem)
    apply ih c
    apply unique
    dsimp only
    rw [←map_add,hc,ha,pow_succ',mul_smul,two_smul]

/-- A discrepancy in the second formal neighborhood has a formal half,
    so tangent interpolation determines the half digit. -/
theorem tangentDigit (D : A →+ V) (F : AddSubgroup A)
    (zero : ∀ x ∈ F, D x = 0)
    (unique : Function.Injective (fun x : A => x+x))
    (x y : A) (eq : ∃ w ∈ F, (x+x)-(y+y)=w+w) :
    D x = D y := by
  obtain ⟨w,hw,h⟩ := eq
  have e : x-y=w := unique (by dsimp only; rw [sub_add_sub_comm, h])
  exact sub_eq_zero.mp (by rw [←map_sub,e,zero w hw])

#print axioms relativePair
#print axioms normHalf
#print axioms allDepths
#print axioms tangentDigit
end Granville.OrbitDescent
