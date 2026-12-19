import Q484.CrystalFull.TransportLineIntrinsic
import Q484.CrystalFull.LegendreShiftActual
import Q484.Katz.Entry77Invariants

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull Polynomial WeierstrassCurve
set_option maxHeartbeats 1600000
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

private theorem entry77LinePolynomial (c : K) :
    let J := legendreShiftModel (C c + X)
    J.c₄ * C (12 : K)⁻¹ = entry77LegA c ∧
    J.c₆ * C (216 : K)⁻¹ = entry77LegB c := by
  intro J
  constructor <;> apply Polynomial.funext <;> intro t <;>
    simp [J,legendreShiftModel,c₄,c₆,b₂,b₄,b₆,entry77LegA,entry77LegB] <;> ring

theorem entry77Line (c u : traceTransportBall K) (hu : ‖(u:K)‖ < 1)
    (T : Matrix (Fin 2) (Fin 2) K)
    (h : TransportLineIntrinsic (legendreShiftModel c) (legendreShiftModel (c+u)) T) :
    TransportLineEndpoint (entry77LegA (c:K)) (entry77LegB (c:K)) (u:K) T := by
  let d : Fin 5 → traceTransportBall K := ![0,-1,0,1,0]
  have hd : ∀ j, jetModelCoeffs (legendreShiftModel (c+u)) j =
      jetModelCoeffs (legendreShiftModel c) j + u * d j := by
    intro j
    fin_cases j <;> simp [jetModelCoeffs,legendreShiftModel,d] <;> ring
  have line := h u d hu hd
  let i := (traceTransportBall K).subtype
  have he : jetModelFive (i ∘ jetModelCoeffs (legendreShiftModel c)) (i ∘ d) =
      legendreShiftModel (C (c:K) + X) := by
    ext1 <;> simp [jetModelFive,i,jetModelCoeffs,legendreShiftModel,d] <;> ring
  obtain ⟨ha,hb⟩ := entry77LinePolynomial (c:K)
  unfold TransportLineFive at line
  dsimp only at line
  rw [he,ha,hb] at line
  exact line

#print axioms entry77Line
end Q484.Katz
