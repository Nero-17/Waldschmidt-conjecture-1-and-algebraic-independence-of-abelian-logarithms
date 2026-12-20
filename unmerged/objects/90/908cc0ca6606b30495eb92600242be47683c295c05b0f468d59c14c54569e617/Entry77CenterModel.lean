import Q484.CrystalFull.JetModelBall
import Q484.CrystalFull.LegendreShiftActual
import Q484.Quant.Loss

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull WeierstrassCurve

def entry77Potential (L K : Type) [Field L] [NormedField K] [Algebra L K] : Prop :=
  ∀ (W : WeierstrassCurve L) [W.IsElliptic], ‖algebraMap L K W.j‖ ≤ 1 →
    ∃ v : VariableChange L,
      let V := (v • W).map (algebraMap L K)
      ‖V.a₁‖ ≤ 1 ∧ ‖V.a₂‖ ≤ 1 ∧ ‖V.a₃‖ ≤ 1 ∧ ‖V.a₄‖ ≤ 1 ∧ ‖V.a₆‖ ≤ 1 ∧ ‖V.Δ‖ = 1

theorem entry77_center_model {L K : Type} [Field L] [NormedField K] [Algebra L K]
    [IsUltrametricDist K] (t₀ : L) [(legendreShiftModel t₀).IsElliptic]
    (hj : IsIntegral ℤ (legendreShiftModel t₀).j) (potential : entry77Potential L K) :
    ∃ (H : WeierstrassCurve (traceTransportBall K)) (_ : H.IsElliptic) (v : VariableChange L),
      H.map (traceTransportBall K).subtype =
        v.map (algebraMap L K) • legendreShiftModel (algebraMap L K t₀) := by
  obtain ⟨v,h₁,h₂,h₃,h₄,h₆,hΔ⟩ := potential (legendreShiftModel t₀)
    (Q484.Quant.integral_norm_le_one (map_isIntegral_int (algebraMap L K) hj))
  let V := (v • legendreShiftModel t₀).map (algebraMap L K)
  let H : WeierstrassCurve (traceTransportBall K) :=
    ⟨⟨V.a₁,h₁⟩,⟨V.a₂,h₂⟩,⟨V.a₃,h₃⟩,⟨V.a₄,h₄⟩,⟨V.a₆,h₆⟩⟩
  have he : H.map (traceTransportBall K).subtype = V := rfl
  refine ⟨H,⟨(jetModelBall_isUnit_iff H.Δ).mpr ?_⟩,v,?_⟩
  · change ‖(traceTransportBall K).subtype H.Δ‖ = 1
    rw [← WeierstrassCurve.map_Δ,he]
    exact hΔ
  · rw [he]
    unfold V
    rw [← map_variableChange]
    have h : (legendreShiftModel t₀).map (algebraMap L K) =
        legendreShiftModel (algebraMap L K t₀) := by
      ext1 <;> simp [legendreShiftModel,WeierstrassCurve.map]
    rw [h]

#print axioms entry77_center_model
end Q484.Katz
