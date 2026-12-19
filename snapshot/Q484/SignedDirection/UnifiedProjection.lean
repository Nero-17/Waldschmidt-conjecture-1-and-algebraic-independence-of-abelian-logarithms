import Q484.SignedDirection.UnifiedJinPoints
import Q484.HeightFull.MarkedUnitOrbitNatural

namespace Q484.JointCrystal
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q484.Geometry Q484.Height Q484.HeightFull Q484.Curve Q484.Readout
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false

theorem windowGroundProjection {K L I : Type} [Field K] [CharZero K] [Field L]
    [Algebra K L] [DecidableEq L] [Fintype I]
    (W : WeierstrassCurve.Affine K) (A : AbelianVariety K)
    (b : A.pointsOver L ≃+ (W.baseChange L).toAffine.Point)
    (points : I → A.points) (P : I → W.Point)
    (read : ∀ i, b (A.extend L (points i)) = abscissaPoint W (algebraMap K L) (P i))
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (u : G ⟶ ∏ᶜ fun _ : I => A.variety)
    [∀ i, IsMonHom (u ≫ Pi.π (fun _ : I => A.variety) i)]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (he : (fun i => markedGroundMap (u ≫ Pi.π (fun _ : I => A.variety) i) R) = points) :
    (fun i => b (mapFieldPoints (u ≫ Pi.π (fun _ : I => A.variety) i)
      (restrictPoints G (fieldPointArrow K L) R))) = fun i => weierstrassBasePoint W L (P i) := by
  funext i
  rw [← markedOrbitNatural, show markedGroundMap (u ≫ Pi.π (fun _ : I => A.variety) i) R =
    points i from congrFun he i]
  exact read i

#print axioms windowGroundProjection
end Q484.JointCrystal
