import Q484.Crystal.TraceTransportBallComplete
import Q484.CrystalFull.JetModelBall

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull IsLocalRing

theorem entry77BallInstances (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [CharZero K] [NormedAlgebra ℚ_[p] K] :
    IsAdicComplete (Ideal.span {(p : traceTransportBall K)}) (traceTransportBall K) ∧
      CharP (ResidueField (traceTransportBall K)) p := by
  have small : ‖(p:K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
  refine ⟨trace_transport_ball_complete (K:=K) p
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) small,?_⟩
  have hz : (p : ResidueField (traceTransportBall K)) = 0 := by
    rw [← map_natCast (residue (traceTransportBall K)),jetModelBall_residue_zero_iff]
    simpa using small
  rw [← CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) hz]
  exact ringChar.charP _

#print axioms entry77BallInstances
end Q484.Katz
