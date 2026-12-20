import Q484.HeightFull.ActualOriginCoordinateAtlas
import Q484.HeightFull.ActionOriginLift
import Q484.HeightFull.ActionPolarRingCubic
import Q484.HeightFull.ActionPolarParam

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
theorem actualOriginCoordinateSupply (a b : K)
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
      picGeoGlueFirst U₀ V ≫ i = second U₀ V d ≫ j := by
  have cubic := actionPolarRingCubic e a b he image
  have hzero := actionPolarOrigin e b u rep 0
  obtain ⟨o,ho⟩ := (actionOriginLift A (actionPolarOpen e b)).mp hzero
  refine ⟨(actualOriginCoordinateOpen e a b cubic).1, ?_, o.left,
    congrArg (fun g => g.left) ho, actualOriginCoordinateAtlas e a b cubic⟩
  apply actualOriginCoordinateCoverPoints e b (actionPolarLe e b hzero)
  intro y hne
  obtain ⟨P,hP,i,hi,coord⟩ := rep y
  apply (affineCoord_ne (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi 2).mp
  intro h
  apply hne
  apply u.injective
  rw [map_zero,← hP]
  apply Point.toAffine_of_Z_eq_zero
  rw [coord 2,h,mul_zero]

#print axioms actualOriginCoordinateSupply
end Q484.HeightFull
