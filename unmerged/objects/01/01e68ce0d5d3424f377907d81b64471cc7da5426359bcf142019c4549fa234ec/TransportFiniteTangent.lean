import Q484.CrystalFull.TransportFiniteLocalField
import Q484.CrystalFull.TransportLineTangentDisk
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
variable {D : Type} [NormedField D] [CharZero D] [IsUltrametricDist D] [CompleteSpace D]
theorem transportFiniteTangent (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] D]
    [FiniteDimensional ℚ_[p] D] (H : WeierstrassCurve (traceTransportBall D)) [H.IsElliptic]
    (d : Fin 5 → traceTransportBall D) :
    let i := (traceTransportBall D).subtype
    let J := jetModelFive (i ∘ jetModelCoeffs H) (i ∘ d)
    TransportLineTangentData (J.c₄ * Polynomial.C (12 : D)⁻¹) (J.c₆ * Polynomial.C (216 : D)⁻¹) := by
  apply transportIntrinsicTangentDisk H d
  intro Z _ same
  obtain ⟨T,hT,_⟩ := transportCrystalFinite p H Z same.symm
  exact ⟨T,hT⟩
#print axioms transportFiniteTangent
end Q484.CrystalFull

