import Q484.HeightFull.ActualVectorAtlasCharts
import Q484.HeightFull.ActualVectorAtlasAction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem fromParameter {K : Type} [Field K] (A : AbelianVariety K)
    (U V : A.variety.left.Opens) (hv : IsAffineOpen V)
    (s : Γ((vectorOpen A V).left,⊤)) (basic : V.toScheme.basicOpen s = V.ι ⁻¹ᵁ U) :
    let b := (vectorOpenLE A (inf_le_right (a := U) (b := V))).left
    ∃ (d : Γ((vectorOpen A (U ⊓ V)).left,⊤)) (X : Scheme.{0})
      (π : X ⟶ A.variety.left) (i : 𝔸(Unit; U.toScheme) ⟶ X)
      (j : 𝔸(Unit; V.toScheme) ⟶ X),
      d * b.appTop s = 1 ∧
      IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π ∧
      IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π ∧
      picGeoGlueFirst U V ≫ i = second U V d ≫ j := by
  intro b
  obtain ⟨d,hd,_⟩ := overlap A U V hv s basic
  obtain ⟨X,π,i,j,hi,hj,glue⟩ := charts U V d
  exact ⟨d,X,π,i,j,hd,hi,hj,glue⟩

#print axioms fromParameter
end
end Q484.HeightFull.ActualVectorAtlas
