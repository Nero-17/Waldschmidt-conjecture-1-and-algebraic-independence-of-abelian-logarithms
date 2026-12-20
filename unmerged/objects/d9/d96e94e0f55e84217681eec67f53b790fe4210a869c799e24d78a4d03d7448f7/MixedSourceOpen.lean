import Q484.Geometry.ReceivingRegular
import Q484.Projection.ChartPullbackOpen
import Q484.Projection.Veronese
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartPhysical
open Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem mixedSourceOpen {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) {r : ℕ}
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (he : emb ≫ projection (Fin r) K = A.variety.hom)
    (δ : Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) :
    ∃ (Idx : Type) (_ : Fintype Idx) (f : A.variety.left ⟶ space Idx K) (j : Idx),
      f ⁻¹ᵁ U K j ≠ ⊥ ∧
      (E.projection.left ≫ f) ⁻¹ᵁ U K j = E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ := by
  obtain ⟨d, form, hd, hform, hopen⟩ := basicOpen_pullback A.variety emb i δ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨g, _, _, hg⟩ := Veronese.reembed A emb he form hform
  have hg' := hg.trans hopen
  have hne : g ⁻¹ᵁ U K none ≠ ⊥ := by
    rw [hg']
    have hmem : E.projection.left (pointSupport E.total base) ∈ A.variety.left.basicOpen δ := hx
    intro hh
    rw [hh] at hmem
    exact hmem
  refine ⟨_, inferInstance, g, none, hne, ?_⟩
  change E.projection.left ⁻¹ᵁ (g ⁻¹ᵁ U K none) = _
  rw [hg']

#print axioms mixedSourceOpen
end Q484.ChartPhysical
