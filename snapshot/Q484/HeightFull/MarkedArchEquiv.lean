import Q484.HeightFull.VectorArchInput
import Q484.HeightFull.VectorArchProjection
import Q484.HeightFull.MarkedCurvePoints
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Main Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Curve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (g₂ g₃ : L)
local notation "W₀" => (markedShort g₂ g₃)
local notation "C₀" => (((W₀).baseChange L).baseChange ℂ).toProjective

theorem markedArchEquiv [(C₀).IsElliptic]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (W₀).a₄ (W₀).a₆))
    (input : VectorArchInput e W₀) :
    ∃ u : A.pointsOver ℂ ≃+ (C₀).toAffine.Point, ∀ y : A.pointsOver ℂ,
      ∃ Q : ellipticTriple C₀, tripleToAffine C₀ Q = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, Q.val j = Q.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j := by
  have ha : (C₀).a₁ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,markedShort]
  have hb : (C₀).a₂ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,markedShort]
  have hc : (C₀).a₃ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,markedShort]
  exact vectorCubicEquiv (F:=L) e W₀ he image rfl rfl rfl
    (vectorCubicLaw e C₀ ha hb hc input.coord)
#print axioms markedArchEquiv
end Q484.HeightFull
