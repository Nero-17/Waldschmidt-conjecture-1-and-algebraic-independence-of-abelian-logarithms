import Q484.HeightFull.N7ChartProjection27
import Q484.HeightFull.ActualArrowDescendBase

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open Q484.Projection.ProjectiveChart Q484.AddSection Q484.AddChange Q484.AddGraph
open Q484.Main Q484.Curve Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem n7ChartAffine28 {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (L : Type) [Field L] [Algebra K L]
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b)) :
    let p := (actualArrowFirst L A.variety).left
    let P := p ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
    let Q := p ⁻¹ᵁ actionPolarOpen e b
    IsAffineOpen Q ∧
    ∃ f : Q.toScheme ⟶ (actionPolarOpen e b).toScheme,
      f ≫ (actionPolarOpen e b).ι = Q.ι ≫ p ∧
      Q.toScheme.basicOpen (f.appTop (actionPolarParam e b)) = Q.ι ⁻¹ᵁ P ∧
      (letI := ((actualArrowTest L A.variety).left.homOfLE
        (inf_le_right (a := P) (b := Q))).appTop.hom.toAlgebra
       IsLocalization.Away (f.appTop (actionPolarParam e b)) Γ((P ⊓ Q).toScheme,⊤)) := by
  let p := (actualArrowFirst L A.variety).left
  haveI : IsAffineHom p := by
    change IsAffineHom (pullback.fst A.variety.hom (fieldSpecMap K L))
    have hf : IsAffineHom (fieldSpecMap K L) := isAffineHom_of_isAffine _
    exact MorphismProperty.pullback_fst _ _ hf
  have hv := (actualOriginCoordinateOpen e a b (actionPolarRingCubic e a b he image)).1
  have hq : IsAffineOpen (p ⁻¹ᵁ actionPolarOpen e b) := hv.preimage p
  haveI : IsAffine (p ⁻¹ᵁ actionPolarOpen e b).toScheme := hq
  exact ⟨hq,n7ChartProjection27 e a b he image p⟩

#print axioms n7ChartAffine28
end Q484.HeightFull
