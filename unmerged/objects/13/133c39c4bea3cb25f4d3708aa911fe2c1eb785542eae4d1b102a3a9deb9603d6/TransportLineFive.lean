import Q484.CrystalFull.JetModelVertical
import Q484.CrystalFull.TransportLineEndpoint
import Q484.Crystal.TraceTransportRamified

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

def TransportLineFive (H : WeierstrassCurve (traceTransportBall K))
    (d : Fin 5 → traceTransportBall K) (u : K) (T : Matrix (Fin 2) (Fin 2) K) : Prop :=
  let i := (traceTransportBall K).subtype
  let J := jetModelFive (i ∘ jetModelCoeffs H) (i ∘ d)
  TransportLineEndpoint (J.c₄ * Polynomial.C (12 : K)⁻¹) (J.c₆ * Polynomial.C (216 : K)⁻¹) u T

theorem transportLineFive_vertical (H : WeierstrassCurve (traceTransportBall K))
    (d : Fin 5 → traceTransportBall K) (c : traceTransportBall K) (u : K)
    (T : Matrix (Fin 2) (Fin 2) K) :
    TransportLineFive (transportVertical c • H) (jetModelVerticalSlope c d) u T ↔
      TransportLineFive H d u T := by
  let J := jetModelFive (jetModelCoeffs H) d
  obtain ⟨h₄,h₆,_⟩ := jetModelVerticalInvariants J (Polynomial.C c)
  unfold TransportLineFive
  dsimp only
  rw [← jetModelFive_map, ← jetModelFive_map, ← jetModelVerticalFive]
  simp only [map_c₄,map_c₆,J] at h₄ h₆ ⊢
  rw [h₄,h₆]

theorem TransportLineFive.unique {H : WeierstrassCurve (traceTransportBall K)}
    {d : Fin 5 → traceTransportBall K} {u : K} {T T' : Matrix (Fin 2) (Fin 2) K}
    (a : TransportLineFive H d u T) (b : TransportLineFive H d u T') : T = T' := by
  unfold TransportLineFive at a b
  exact TransportLineEndpoint.unique a b

theorem TransportLineFive.vertical_unique {H : WeierstrassCurve (traceTransportBall K)}
    {d : Fin 5 → traceTransportBall K} {u : K} {T T' : Matrix (Fin 2) (Fin 2) K}
    (c : traceTransportBall K) (a : TransportLineFive H d u T)
    (b : TransportLineFive (transportVertical c • H) (jetModelVerticalSlope c d) u T') : T = T' :=
  a.unique ((transportLineFive_vertical H d c u T').mp b)

#print axioms transportLineFive_vertical
#print axioms TransportLineFive.unique
#print axioms TransportLineFive.vertical_unique
end Q484.CrystalFull
