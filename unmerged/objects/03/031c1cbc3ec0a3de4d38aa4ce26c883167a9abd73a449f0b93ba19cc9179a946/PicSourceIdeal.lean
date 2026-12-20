import Q484.HeightFull.ActionPicBundle
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.AddGraph Q484.Main Q484.Curve WeierstrassCurve.Projective
open Q484.Height.MarkedProjection
attribute [local instance] sectionAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}

noncomputable def picSourceIdeal (e : C.variety.left ⟶ space (Fin 3) K)
    [IsClosedImmersion e] (W : C.variety.left.Opens) :
    Ideal Γ((vectorOpen C W).left, ⊤) :=
  if hw : W ≤ e ⁻¹ᵁ U K 1 then
    Ideal.span ({(vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 0),
      (vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 2)} :
      Set Γ((vectorOpen C W).left, ⊤))
  else ⊥

theorem picSourceIdeal_plane (e : C.variety.left ⟶ space (Fin 3) K)
    [IsClosedImmersion e] (W : C.variety.left.Opens) (hw : W ≤ e ⁻¹ᵁ U K 1) :
    picSourceIdeal (C:=C) e W =
    Ideal.span ({(vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 0),
      (vectorOpenLE C hw).left.appTop (vectorOpenPivotRatio e 2)} :
      Set Γ((vectorOpen C W).left, ⊤)) := by
  unfold picSourceIdeal
  exact dif_pos hw

#print axioms picSourceIdeal_plane
end Q484.HeightFull

