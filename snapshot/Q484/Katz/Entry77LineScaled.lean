import Q484.CrystalFull.TransportLineIntrinsic
import Q484.CrystalFull.LegendreShiftActual
import Q484.Katz.Entry77Scaled

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull Polynomial WeierstrassCurve
set_option maxHeartbeats 1600000
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem entry77LineScaledPolynomial (c δ : K) (v : VariableChange K) :
    let J := v.map Polynomial.C • legendreShiftModel (C c + C δ * X)
    J.c₄ * C (12 : K)⁻¹ = entry77ScaledA c δ (v.u.val⁻¹) ∧
    J.c₆ * C (216 : K)⁻¹ = entry77ScaledB c δ (v.u.val⁻¹) := by
  have hu : ((v.map Polynomial.C).u⁻¹ : (Polynomial K)ˣ).val = C (v.u.val⁻¹) := by
    change C ((v.u⁻¹ : Kˣ) : K) = _
    rw [Units.val_inv_eq_inv_val]
  dsimp only
  rw [variableChange_c₄,variableChange_c₆,hu]
  constructor <;> apply Polynomial.funext <;> intro t <;>
    simp [legendreShiftModel,c₄,c₆,b₂,b₄,b₆,entry77ScaledA,entry77ScaledB] <;> ring

theorem entry77LineScaled {H H' : WeierstrassCurve (traceTransportBall K)}
    (c δ : K) (v : VariableChange K) (u : traceTransportBall K)
    (d : Fin 5 → traceTransportBall K) (hu : ‖(u:K)‖ < 1)
    (hd : ∀ j, jetModelCoeffs H' j = jetModelCoeffs H j + u*d j)
    (he : (jetModelFive (jetModelCoeffs H) d).map (Polynomial.mapRingHom (traceTransportBall K).subtype) =
      v.map Polynomial.C • legendreShiftModel (C c + C δ * X))
    (T : Matrix (Fin 2) (Fin 2) K) (h : TransportLineIntrinsic H H' T) :
    TransportLineEndpoint (entry77ScaledA c δ (v.u.val⁻¹))
      (entry77ScaledB c δ (v.u.val⁻¹)) (u:K) T := by
  have line := h u d hu hd
  obtain ⟨ha,hb⟩ := entry77LineScaledPolynomial c δ v
  unfold TransportLineFive at line
  dsimp only at line
  rw [← jetModelFive_map,he,ha,hb] at line
  exact line

#print axioms entry77LineScaled
end Q484.Katz
