import Q484.Rank.D11DescendConn23
import Q484.Rank.D11GroupImage23
namespace Q484.Rank
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Q484.Geometry
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem d11_descend_group23 (A : AbelianVariety ℚ) :
    letI := baseTopology A Ω
    ∀ H : AddSubgroup (A.pointsOver Ω), IsClosed (H : Set (A.pointsOver Ω)) →
    IsConnected (H : Set (A.pointsOver Ω)) →
    (∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H) →
    ∃ (X : Over (Spec (.of ℚ))) (i : X ⟶ A.variety), IsClosedImmersion i.left ∧
      AlgebraicGeometry.IsReduced X.left ∧
      ConnectedSpace ↥(pullback X.hom (fieldSpecMap ℚ Ω) : Scheme) ∧
      (∀ x : A.pointsOver Ω, x ∈ H ↔
        ∃ y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X, y ≫ i = x.toMul) ∧
      LocallyOfFiniteType X.hom ∧ Flat X.hom ∧
      (GeometricallyReduced X.hom → ∃ (_ : GrpObj X) (_ : IsCommMonObj X), IsMonHom i) := by
  letI := baseTopology A Ω
  intro H hc hk hg
  obtain ⟨X,i,hi,hr,hkX,h⟩ := d11_descend_conn23 A H hc hk hg
  have ht : LocallyOfFiniteType X.hom := by rw [← Over.w i]; infer_instance
  have hf : Flat X.hom := by infer_instance
  refine ⟨X,i,hi,hr,hkX,h,ht,hf,?_⟩
  intro hred
  exact d11GroupImage23 A i H h
#print axioms d11_descend_group23
end Q484.Rank
