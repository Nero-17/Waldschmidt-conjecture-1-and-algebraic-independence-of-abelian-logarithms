import Q484.HeightFull.GoodOpenGroup

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull

theorem actionCubicGroup {K : Type} [Field K] {X Y : Over (Spec (CommRingCat.of K))}
    [GrpObj Y] [IsCommMonObj Y] (e : X ≅ Y) :
    ∃ (_ : GrpObj X) (_ : IsCommMonObj X), IsMonHom e.hom ∧ IsMonHom e.inv := by
  letI := GrpObj.ofIso e.symm
  have h := Q484.Height.goodOpenTransport e.symm
  refine ⟨inferInstance, h.1, ?_, h.2⟩
  change IsMonHom e.symm.inv
  infer_instance

end Q484.HeightFull

#print axioms Q484.HeightFull.actionCubicGroup
