import Q484.HeightFull.ActualPolarGlueInputN7
import Q484.HeightFull.ActualOriginCoordinateSupply

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry Q484.Projection.ProjectiveChart Q484.Local Q484.AddSection ActualVectorAtlas
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]

open Q484.AddChange Q484.AddGraph Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
attribute [local instance] MvPolynomial.weightedGradedAlgebra
theorem ActualVectorAtlas.actualPolarGlueOpenN7 (a b : K)
    (he : e ≫ projection (Fin 3) K = A.variety.hom) (image : Set.range e = ↑(vectorCubicSet a b))
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : A.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j) :
    let U₀ := e ⁻¹ᵁ U K 2
    let V := actionPolarOpen e b
    let r := (vectorOpenLE A (inf_le_right (a := U₀) (b := V))).left
    IsAffineOpen V ∧ U₀ ⊔ V = ⊤ ∧
    ∃ o : Spec (.of K) ⟶ V.toScheme,
      o ≫ V.ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left ∧
    ∃ (d : Γ((vectorOpen A (U₀ ⊓ V)).left,⊤)) (X : Scheme.{0})
      (π : X ⟶ A.variety.left) (i : 𝔸(Unit; U₀.toScheme) ⟶ X)
      (j : 𝔸(Unit; V.toScheme) ⟶ X),
      d * r.appTop (actionPolarParam e b) = 1 ∧
      IsPullback (𝔸(Unit; U₀.toScheme) ↘ U₀.toScheme) i U₀.ι π ∧
      IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π ∧
      picGeoGlueFirst U₀ V ≫ i = second U₀ V d ≫ j ∧ Smooth π ∧ Smooth (π ≫ A.variety.hom) := by
  obtain ⟨hv,cover,o,ho,_⟩ := actualOriginCoordinateSupply e a b he image u rep
  have basic := (actualOriginCoordinateOpen e a b (actionPolarRingCubic e a b he image)).2
  exact ⟨hv,cover,o,ho,actualPolarGlueInputN7 e b hv basic cover⟩

#print axioms ActualVectorAtlas.actualPolarGlueOpenN7
end Q484.HeightFull
