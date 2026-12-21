import Q484.Crystal.ExceptionNeroSpecialN7JointLift23

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
variable {L : Type} [Field L] [DecidableEq L]
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7LiftSource23
    {S X Y : Over (Spec (.of L))} [GrpObj Y]
    (sm : S ≅ X) (phi : X ≅ Y)
    (D₀ : WeierstrassCurve.Affine L) [D₀.IsElliptic]
    (pt : (U ⟶ Y) ≃* Multiplicative D₀.Point)
    {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (ident : G ≃+ H) (pick : H ≃+ D₀.Point)
    (xpt : (U ⟶ X) → H)
    (hphi : ∀ P, (pt (P ≫ phi.hom)).toAdd = pick (xpt P)) :
    let point := fun P : U ⟶ S => ident.symm (xpt (P ≫ sm.hom))
    Function.Injective point ∧
      ∀ P, (pt (P ≫ (sm.trans phi).hom)).toAdd = (ident.trans pick) (point P) := by
  intro point
  have mark : ∀ P, (pt (P ≫ (sm.trans phi).hom)).toAdd =
      (ident.trans pick) (point P) := by
    intro P
    rw [Iso.trans_hom, ← Category.assoc, hphi]
    exact (congrArg pick (ident.apply_symm_apply (xpt (P ≫ sm.hom)))).symm
  refine ⟨?_, mark⟩
  intro P Q h
  apply (cancel_mono (sm.trans phi).hom).mp
  apply pt.injective
  apply Multiplicative.toAdd.injective
  rw [mark, mark, h]

#print axioms specialN7LiftSource23
end Q484.Crystal.NeroFirstCopy
