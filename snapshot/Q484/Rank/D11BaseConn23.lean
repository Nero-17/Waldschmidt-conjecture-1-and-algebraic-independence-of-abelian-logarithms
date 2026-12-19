import Q484.Rank.D11GeometricConn23
import Q484.Spread.GroupExtensionPoints

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency false

theorem d11BaseConn23 (A : AbelianVariety ℚ)
    (X : Over (Spec (.of ℚ))) (i : X ⟶ A.variety) [IsClosedImmersion i.left]
    (H : AddSubgroup (A.pointsOver Ω))
    (hc : letI := baseTopology A Ω; IsConnected (H : Set (A.pointsOver Ω)))
    (hr : ∀ x : A.pointsOver Ω, x ∈ H ↔
      ∃ y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X, y ≫ i = x.toMul) :
    ConnectedSpace ↥(pullback X.hom (fieldSpecMap ℚ Ω) : Scheme) := by
  letI : LocallyOfFiniteType X.hom := by
    rw [← Over.w i]
    infer_instance
  have sq := Q484.Spread.baseChangeSquare (fieldSpecMap ℚ Ω) i
  letI : IsClosedImmersion ((Over.pullback (fieldSpecMap ℚ Ω)).map i).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance
  exact d11GeometricConn23 A X i ((Over.pullback (fieldSpecMap ℚ Ω)).map i).left
    sq.w (Over.w ((Over.pullback (fieldSpecMap ℚ Ω)).map i)) H hc hr

#print axioms d11BaseConn23
end Q484.Rank
