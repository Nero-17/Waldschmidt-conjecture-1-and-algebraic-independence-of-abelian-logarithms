import Q484.HeightFull.ActionRankLocalizeLimit
import Q484.HeightFull.ActualPicSource
import Q484.SignedDirection.InjectActualOrbit

namespace Q484.HeightFull
open Q484.Geometry Q484.Height Q484.JointCrystal Q484.Readout
open Q484.Height.MarkedProjectionData Q484.Division Q484.Height.IntegralTorus
open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.HeightComplex
open Q484.HeightFull.MarkedArchClassical
open scoped Classical
local notation "Kbar" => AlgebraicClosure ℚ
theorem n6GeoActual (W : WeierstrassCurve.Affine ℤ)
    (sources : ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      ActualPolarCube g₂ g₃ ∧
      ActionComplement L ∧ActionIsogenyInverse L ∧
      (∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R Kbar) ∧
      ActionRankMilneExtension L ∧ActionRankLocalizeInput L ∧
      PicBostData g₂ g₃) :
    ∀ (L : IntermediateField ℚ Kbar) [NumberField L] [Algebra L ℂ]
      [IsGalois L Kbar],
      let g₂ := algebraMap ℚ L ((W.c₄ : ℚ)/12)
      let g₃ := algebraMap ℚ L ((W.c₆ : ℚ)/216)
      ActualPolarCube g₂ g₃ ∧
      ActionComplement L ∧ActionIsogenyInverse L ∧
      (∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R Kbar) ∧
      ActionRankMilneExtension L ∧ActionRankLimit L ∧
      PicBostData g₂ g₃ := by
  intro L₀ _ _ _
  obtain ⟨pic,comp,inv,low,ext,localize,bost⟩ := sources L₀
  exact ⟨pic,comp,inv,low,ext,actionRankLocalizeLimit localize,bost⟩

#print axioms n6GeoActual
end Q484.HeightFull

