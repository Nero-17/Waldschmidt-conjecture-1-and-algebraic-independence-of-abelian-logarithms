import Q484.HeightFull.Coordinates

namespace Q484.Height

variable {I G F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- Extend the two tables on the same lifted Mordell–Weil basis, over the
original coefficient field, before any embedding in a comparison field. -/
theorem rankPair (e : Module.Basis I F W) (P : I → G)
    (η : G → G → F) (ω : G → F) (hsymm : ∀ x y, η x y = η y x) :
    ∃ B : LinearMap.BilinForm F W, ∃ f : W →ₗ[F] F, ∃ h : Sym2 I → F,
      (∀ i j, B (e i) (e j) = h s(i,j)) ∧
      (∀ i j, h s(i,j) = η (P i) (P j)) ∧ ∀ i, f (e i) = ω (P i) := by
  classical
  let h : Sym2 I → F := Sym2.lift ⟨fun i j => η (P i) (P j), fun _ _ => hsymm _ _⟩
  refine ⟨e.constr F (fun i => e.constr F (fun j => h s(i,j))),
    e.constr F (fun i => ω (P i)), h, ?_, fun _ _ => rfl, ?_⟩
  · intro i j
    simp only [Module.Basis.constr_basis]
  · intro i
    simp only [Module.Basis.constr_basis]

/-- Equality on the marked points suffices for both extensions. -/
theorem rankPair_ext (e : Module.Basis I F W)
    {B B' : LinearMap.BilinForm F W} {f f' : W →ₗ[F] F}
    (hb : ∀ i j, B (e i) (e j) = B' (e i) (e j))
    (hf : ∀ i, f (e i) = f' (e i)) :
    B = B' ∧ f = f' :=
  ⟨e.ext (fun i => e.ext (hb i)), e.ext hf⟩

end Q484.Height

#print axioms Q484.Height.rankPair
#print axioms Q484.Height.rankPair_ext
