import Q484.Rank.D11DescendImage23
import Q484.Rank.D11BaseConn23

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency false

theorem d11_descend_conn23 (A : AbelianVariety ℚ) :
    letI := baseTopology A Ω
    ∀ H : AddSubgroup (A.pointsOver Ω), IsClosed (H : Set (A.pointsOver Ω)) →
    IsConnected (H : Set (A.pointsOver Ω)) →
    (∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H) →
    ∃ (X : Over (Spec (.of ℚ))) (i : X ⟶ A.variety), IsClosedImmersion i.left ∧
      AlgebraicGeometry.IsReduced X.left ∧
      ConnectedSpace ↥(pullback X.hom (fieldSpecMap ℚ Ω) : Scheme) ∧
      ∀ x : A.pointsOver Ω, x ∈ H ↔
        ∃ y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X, y ≫ i = x.toMul := by
  letI := baseTopology A Ω
  intro H hc hk hg
  obtain ⟨X,i,hi,hr,h⟩ := d11_descend_image23 A H hc hg
  exact ⟨X,i,hi,hr,d11BaseConn23 A X i H hk h,h⟩

#print axioms d11_descend_conn23
end Q484.Rank
