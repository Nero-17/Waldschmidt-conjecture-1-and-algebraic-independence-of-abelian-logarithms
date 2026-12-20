import Q484.HeightFull.N6RawOrigin
import Q484.HeightFull.N6OriginData
import Q484.HeightFull.ActualRank63Columns
import Q484.HeightFull.ActualPolarMilne
import Q484.HeightFull.N6MilneComplement
import Q484.HeightFull.DescendStageSpread

namespace Q484.HeightFull
open Q484.Geometry Q484.Height Q484.Height.IntegralTorus
open scoped Classical
local notation "Kbar" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000

theorem n6GeometricSourcesOrigin (W : WeierstrassCurve.Affine ℤ)
    (inputs : ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      (∀ C : AbelianVariety L, PicIdealMilne65 C) ∧ 
      N6MilneComplement L ∧ ActionIsogenyInverse L ∧
      (∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R Kbar) ∧
      ActionRankMilneExtension L ∧
      N6RawOrigin g₂ g₃) :
    ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      ActualPolarCube g₂ g₃ ∧ 
      ActionComplement L ∧ ActionIsogenyInverse L ∧
      (∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R Kbar) ∧
      ActionRankSpread L ∧
      N6OriginData g₂ g₃ := by
  intro L num alg gal
  obtain ⟨milne, complement, inverse, lower, extend, bost⟩ := inputs L
  exact ⟨actualPolarCubeOfMilne _ _ milne, n6MilneComplement extend complement, inverse, lower,
    descendStageSpread extend, n6RawOrigin _ _ bost⟩

#print axioms n6GeometricSourcesOrigin
end Q484.HeightFull

