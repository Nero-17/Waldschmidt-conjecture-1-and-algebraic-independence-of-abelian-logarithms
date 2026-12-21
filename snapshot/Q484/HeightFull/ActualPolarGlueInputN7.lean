import Q484.HeightFull.ActualVectorAtlasCubic
import Q484.HeightFull.ActualVectorAtlasGeometry
import Q484.HeightFull.ActionPolarParam

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option quotPrecheck false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 240000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (emb : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb] (b : K)
local notation "U₀" => (emb ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen (C:=A) emb b)
local notation "I₀" => (U₀ ⊓ V₀ : A.variety.left.Opens)

theorem actualPolarGlueInputN7 (hv : IsAffineOpen V₀)
    (basic : (V₀).toScheme.basicOpen (actionPolarParam emb b) = (V₀).ι ⁻¹ᵁ U₀)
    (cover : U₀ ⊔ V₀ = ⊤) :
    ∃ (d : Γ((I₀).toScheme,⊤)) (X : Scheme.{0}) (π : X ⟶ A.variety.left)
      (i : 𝔸(Unit; (U₀).toScheme) ⟶ X) (j : 𝔸(Unit; (V₀).toScheme) ⟶ X),
      d * (A.variety.left.homOfLE (show I₀ ≤ V₀ from inf_le_right)).appTop
        (actionPolarParam emb b) = 1 ∧
      IsPullback (𝔸(Unit; (U₀).toScheme) ↘ (U₀).toScheme) i (U₀).ι π ∧
      IsPullback (𝔸(Unit; (V₀).toScheme) ↘ (V₀).toScheme) j (V₀).ι π ∧
      picGeoGlueFirst U₀ V₀ ≫ i = second U₀ V₀ d ≫ j ∧
      Smooth π ∧ Smooth (π ≫ A.variety.hom) := by
  obtain ⟨d,X,π,i,j,hd,hi,hj,glue⟩ :=
    fromParameter A U₀ V₀ hv (actionPolarParam emb b) basic
  haveI : Smooth π := (geometry A cover hi hj).1
  exact ⟨d,X,π,i,j,hd,hi,hj,glue,inferInstance,inferInstance⟩

#print axioms actualPolarGlueInputN7
end
end Q484.HeightFull.ActualVectorAtlas
