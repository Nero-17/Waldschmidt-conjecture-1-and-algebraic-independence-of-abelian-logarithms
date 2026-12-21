import Q484.HeightFull.N7ChartOpen26

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Q484.AddSection Q484.AddChange Q484.AddGraph Q484.Main Q484.Curve Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem n7ChartProjection27 {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    {X : Scheme.{0}} (p : X ⟶ A.variety.left)
    [IsAffine (p ⁻¹ᵁ actionPolarOpen e b).toScheme] :
    let P := p ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
    let Q := p ⁻¹ᵁ actionPolarOpen e b
    ∃ f : Q.toScheme ⟶ (actionPolarOpen e b).toScheme,
      f ≫ (actionPolarOpen e b).ι = Q.ι ≫ p ∧
      Q.toScheme.basicOpen (f.appTop (actionPolarParam e b)) = Q.ι ⁻¹ᵁ P ∧
      (letI := (X.homOfLE (inf_le_right (a := P) (b := Q))).appTop.hom.toAlgebra
       IsLocalization.Away (f.appTop (actionPolarParam e b)) Γ((P ⊓ Q).toScheme,⊤)) := by
  exact ⟨_,morphismRestrict_ι p (actionPolarOpen e b),
    n7ChartOpen26 e a b he image p _ (morphismRestrict_ι p (actionPolarOpen e b))⟩

#print axioms n7ChartProjection27
end Q484.HeightFull
