import Q484.Rank.D11DescendFull23

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local notation "Ω" => AlgebraicClosure ℚ

theorem d11_descend_image23 (A : AbelianVariety ℚ) :
    letI := baseTopology A Ω
    ∀ H : AddSubgroup (A.pointsOver Ω), IsClosed (H : Set (A.pointsOver Ω)) →
    (∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H) →
    ∃ (X : Over (Spec (.of ℚ))) (i : X ⟶ A.variety), IsClosedImmersion i.left ∧
      AlgebraicGeometry.IsReduced X.left ∧ ∀ x : A.pointsOver Ω,
        x ∈ H ↔ ∃ y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X, y ≫ i = x.toMul := by
  letI := baseTopology A Ω
  intro H hc hg
  obtain ⟨U,hu,he⟩ : ∃ U : Set (pullback A.variety.hom (fieldSpecMap ℚ Ω) : Scheme),
      IsOpen U ∧ baseSupport A Ω ⁻¹' U = (H : Set (A.pointsOver Ω))ᶜ := hc.isOpen_compl
  let W : Closeds (pullback A.variety.hom (fieldSpecMap ℚ Ω) : Scheme) :=
    ⟨Uᶜ,hu.isClosed_compl⟩
  let J := Scheme.IdealSheafData.vanishingIdeal W
  have eq : baseSupport A Ω ⁻¹' Set.range J.subschemeι = (H : Set (A.pointsOver Ω)) := by
    rw [J.range_subschemeι]
    change baseSupport A Ω ⁻¹' Uᶜ = _
    rw [Set.preimage_compl,he,compl_compl]
  have hs : ∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ x : A.pointsOver Ω,
      σ • x ∈ baseSupport A Ω ⁻¹' Set.range J.subschemeι ↔
        x ∈ baseSupport A Ω ⁻¹' Set.range J.subschemeι := by
    rw [eq]
    intro σ x
    change σ • x ∈ H ↔ x ∈ H
    exact ⟨fun h => by simpa only [inv_smul_smul] using hg σ⁻¹ _ h, hg σ x⟩
  obtain ⟨X,i,hi,hr,h⟩ := d11_descend_full A J.subschemeι hs
  refine ⟨X,i,hi,hr,fun x => ?_⟩
  change x ∈ (H : Set (A.pointsOver Ω)) ↔ _
  rw [← eq]
  exact h x

#print axioms d11_descend_image23
end Q484.Rank
