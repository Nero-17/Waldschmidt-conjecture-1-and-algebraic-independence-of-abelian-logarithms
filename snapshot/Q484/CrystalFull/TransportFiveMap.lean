import Q484.CrystalFull.TransportFiveMapCore
import Q484.CrystalFull.TransportLineDescend

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve
variable {K E : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField E] [CharZero E] [IsUltrametricDist E] [CompleteSpace E]

theorem TransportLineFive.descend (ι : K →+* E) (hi : Isometry ι)
    (j : traceTransportBall K →+* traceTransportBall E) (hj : ∀ x, (j x : E) = ι x)
    {H : WeierstrassCurve (traceTransportBall K)} {d : Fin 5 → traceTransportBall K}
    {u : K} {T : Matrix (Fin 2) (Fin 2) E}
    (h : TransportLineFive (H.map j) (j ∘ d) (ι u) T) :
    ∃ U, TransportLineFive H d u U ∧ U.map ι = T :=
  TransportLineEndpoint.descend ι hi (TransportLineFive.mapEndpoint ι j hj h)

#print axioms TransportLineFive.descend
end Q484.CrystalFull
