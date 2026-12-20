import Q484.HeightFull.ActualOriginCoordinateSupply
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry Q484.Projection.ProjectiveChart Q484.Local Q484.AddSection ActualVectorAtlas
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Q484.AddChange Q484.AddGraph Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
def N6OriginRepresentative {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) : Prop :=
  ∃ (W : WeierstrassCurve.Affine ℂ) (_ : W.IsElliptic) (u : A.pointsOver ℂ ≃+ W.Point),
    ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j
end Q484.HeightFull
