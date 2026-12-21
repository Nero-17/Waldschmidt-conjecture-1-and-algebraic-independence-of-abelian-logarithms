import JActual16
import Q484.QuantFull.Endpoint
namespace Q484.QuantTheta
open Q484.Quant
variable {ι M : Type} [Fintype ι] [Nonempty ι] [NormedField M] [CharZero M]
  [IsUltrametricDist M] [IsAlgClosed M] {l : ι → M} {r d : ℕ} {E : ℝ}
theorem exactHeightUniformScaled
    (h : ExactHeightMeasure l (d*r) E)
    (he : criticalExponent (Fintype.card ι) (d*r) < E) :
    UniformFieldMeasure l r d E :=
  uniformFieldMeasure_iff.mpr (h.toField he)
end Q484.QuantTheta
