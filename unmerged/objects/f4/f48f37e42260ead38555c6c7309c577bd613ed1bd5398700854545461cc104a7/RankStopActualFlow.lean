import Q484.HeightFull.ChosenPsiUniformModel

namespace Q484.Height
open Q484.HeightDisk

theorem rankStopActualFlow (E : WeierstrassCurve.Affine ℤ) :
    let Wbase : WeierstrassCurve ℚ := E.map (Int.castRingHom ℚ)
    ∃ W T₁ : PowerSeries ℚ, LongWEquation Wbase W ∧
      PowerSeries.derivative (PowerSeries.X*T₁) =
        PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W) ∧
      Wbase.b₂ = (E.b₂ : ℚ) ∧ Wbase.c₄ / 12 = (E.c₄ : ℚ) / 12 ∧
      Wbase.c₆ / 216 = (E.c₆ : ℚ) / 216 := by
  intro Wbase
  obtain ⟨W,hw,_⟩ := longW_existsUnique Wbase
  obtain ⟨T₁,hflow⟩ := formalFlowExists (longField Wbase W)
  refine ⟨W,T₁,hw,hflow,?_,?_,?_⟩ <;>
    simp [Wbase, WeierstrassCurve.map_b₂, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]

#print axioms rankStopActualFlow
end Q484.Height
