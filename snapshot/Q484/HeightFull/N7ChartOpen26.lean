import Q484.HeightFull.N7ClearOpen25
import Q484.HeightFull.ActualOriginCoordinateSupply

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Q484.AddSection Q484.AddChange Q484.AddGraph Q484.Main Q484.Curve Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem n7ChartOpen26 {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    {X : Scheme.{0}} (p : X ⟶ A.variety.left)
    (f : (p ⁻¹ᵁ actionPolarOpen e b).toScheme ⟶ (actionPolarOpen e b).toScheme)
    (hf : f ≫ (actionPolarOpen e b).ι = (p ⁻¹ᵁ actionPolarOpen e b).ι ≫ p)
    [IsAffine (p ⁻¹ᵁ actionPolarOpen e b).toScheme] :
    let P := p ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
    let Q := p ⁻¹ᵁ actionPolarOpen e b
    let u := f.appTop (actionPolarParam e b)
    Q.toScheme.basicOpen u = Q.ι ⁻¹ᵁ P ∧
      (letI := (X.homOfLE (inf_le_right (a := P) (b := Q))).appTop.hom.toAlgebra
       IsLocalization.Away u Γ((P ⊓ Q).toScheme,⊤)) := by
  let P := p ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
  let Q := p ⁻¹ᵁ actionPolarOpen e b
  have eq := (actualOriginCoordinateOpen e a b (actionPolarRingCubic e a b he image)).2
  have h : Q.toScheme.basicOpen (f.appTop (actionPolarParam e b)) = Q.ι ⁻¹ᵁ P := by
    erw [← Scheme.preimage_basicOpen_top f (actionPolarParam e b),eq]
    change (f ≫ (actionPolarOpen e b).ι) ⁻¹ᵁ (e ⁻¹ᵁ U K 2) =
      (Q.ι ≫ p) ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
    rw [hf]
  exact ⟨h,n7ClearOpen25 P Q _ h⟩

#print axioms n7ChartOpen26
end Q484.HeightFull
