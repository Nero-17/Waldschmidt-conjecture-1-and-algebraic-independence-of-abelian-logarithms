import Q484.CrystalFull.TransportLineIntrinsic
namespace Q484.CrystalFull
open Q484.Crystal PowerSeries
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 3000000

theorem actualIntrinsicIdentity {H : WeierstrassCurve (traceTransportBall K)}
    {T : Matrix (Fin 2) (Fin 2) K} (a : TransportLineIntrinsic H H T) : T = 1 := by
  have atZero : TransportLineFive H 0 (0 : K) T :=
    a 0 0 (by simp) (by intro j; simp)
  obtain ⟨_,L,conv,eq,init,_⟩ := atZero
  refine eq.symm.trans (Eq.trans ?_ init)
  ext i j
  change jetAt (0 : K) ⟨L i j, conv i j⟩ = constantCoeff (L i j)
  rw [jetAt_apply, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, mul_zero]
end Q484.CrystalFull
