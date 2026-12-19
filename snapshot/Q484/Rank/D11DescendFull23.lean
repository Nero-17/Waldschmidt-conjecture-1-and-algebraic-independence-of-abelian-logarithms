import Q484.Rank.D11Subscheme
import Q484.HeightFull.DescendStable
import Q484.HeightFull.DescendOrbit
namespace Q484.Rank
open Q484.Geometry Q484.HeightFull CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Q484.HeightFull.ProductBase
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local notation "Ω" => AlgebraicClosure ℚ
theorem d11_descend_full (A : AbelianVariety ℚ) {Z : Scheme}
    (j : Z ⟶ pullback A.variety.hom (fieldSpecMap ℚ Ω)) [IsClosedImmersion j]
    (hs : ∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ x : A.pointsOver Ω,
      σ • x ∈ baseSupport A Ω ⁻¹' Set.range j ↔ x ∈ baseSupport A Ω ⁻¹' Set.range j) :
    ∃ (X : Over (Spec (.of ℚ))) (i : X ⟶ A.variety), IsClosedImmersion i.left ∧
      AlgebraicGeometry.IsReduced X.left ∧ ∀ x : A.pointsOver Ω,
        baseSupport A Ω x ∈ Set.range j ↔
          ∃ y : Over.mk (fieldSpecMap ℚ Ω) ⟶ X, y ≫ i = x.toMul := by
  have : IsIntegralHom (fieldSpecMap ℚ Ω) := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap ℚ Ω)))
    rw [IsIntegralHom.SpecMap_iff]
    exact fun z => Algebra.IsIntegral.isIntegral z
  let π := pullback.fst A.variety.hom (fieldSpecMap ℚ Ω)
  let W : Closeds A.variety.left :=
    ⟨Set.range (j ≫ π), (j ≫ π).isClosedMap.isClosed_range⟩
  obtain ⟨X,i,hi,hr,h⟩ := d11_scheme A W
  refine ⟨X,i,hi,hr,fun x => ?_⟩
  refine (descendStable (B := A) (j := j) hs (descendOrbit A) x).trans ?_
  change (baseLift A Ω x ≫ pullback.fst _ _) (⊥ : PrimeSpectrum Ω) ∈ W ↔ _
  rw [baseLift_fst]
  exact h x
#print axioms d11_descend_full
end Q484.Rank
