import Q484.Katz.Entry77Canonical
import Q484.Katz.Entry77Unramified

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull IsLocalRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3000000

theorem entry77Canonical {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K]
    [CompleteSpace K] [CharZero K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [Algebra (ZMod p) (ResidueField (traceTransportBall K))]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (same : H.map (residue _) = H'.map (residue _))
    (alg : ∀ i, IsAlgebraic (ZMod p) (residue (traceTransportBall K) (jetModelCoeffs H i))) :
    ∃! B : Matrix (Fin 2) (Fin 2) K, B.det = 1 ∧ TransportLineIntrinsic H H' B⁻¹ := by
  letI := transport_ball_algebra p K
  obtain ⟨S,comp,r,hq,hpow,hx,compM,hu,hball,f,hf,inj,hℓ,L,good,red,_⟩ :=
    entry77Unramified (p:=p) hπ H alg
  letI := comp
  letI := compM
  letI := good
  exact entry77CanonicalLift hq hpow hx hu hball f hf inj hℓ hπ L H H' same red

#print axioms entry77Canonical
end Q484.Katz
