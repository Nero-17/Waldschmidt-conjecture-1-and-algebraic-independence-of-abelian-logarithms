import Q484.Katz.Entry77ScaledLine
import Q484.Katz.Entry77LineScaled

namespace Q484.Katz
open WeierstrassCurve Q484.Crystal Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
  {prime : ℕ} [Fact prime.Prime] {B : Matrix (Fin 2) (Fin 2) K}

theorem Entry77Pure.longSolution (h : Entry77Pure L prime B) (t₀ t e : L)
    (a : Lˣ) (v : VariableChange K) (ha : algebraMap L K a.val = v.u.val⁻¹)
    {H H' : WeierstrassCurve (traceTransportBall K)}
    (u : traceTransportBall K) (δ : K) (hδ : δ ≠ 0)
    (eq : algebraMap L K t₀ + δ*(u:K) = algebraMap L K t)
    (d : Fin 5 → traceTransportBall K) (hu : ‖(u:K)‖ < 1)
    (hd : ∀ j, jetModelCoeffs H' j = jetModelCoeffs H j + u*d j)
    (he : (jetModelFive (jetModelCoeffs H) d).map (Polynomial.mapRingHom (traceTransportBall K).subtype) =
      v.map Polynomial.C • legendreShiftModel (Polynomial.C (algebraMap L K t₀) + Polynomial.C δ * Polynomial.X))
    (line : TransportLineIntrinsic H H' B⁻¹) :
    let D := entry77ScaledD (u:K) (algebraMap L K t₀) δ
    let x := entry77ScaledX (u:K) (algebraMap L K t₀) δ
    ∀ f g : entry77Ring (u:K), D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
    entry77Center (u:K) f = 1 → entry77Center (u:K) g = 0 →
    entry77Center (u:K) (D f) = algebraMap L K e → entry77Center (u:K) (D g) = 1 →
    entry77Endpoint (u:K) f * entry77Endpoint (u:K) (D g) - entry77Endpoint (u:K) g * entry77Endpoint (u:K) (D f) = 1 ∧
    ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![entry77Endpoint (u:K) f,entry77Endpoint (u:K) g;
        entry77Endpoint (u:K) (D f),entry77Endpoint (u:K) (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  apply h.scaledLine t₀ t e a (u:K) δ hδ eq
  rw [ha]
  exact entry77LineScaled _ _ v u d hu hd he _ line

#print axioms Entry77Pure.longSolution
end Q484.Katz
