import Q484.Quant.Reduction
import Q484.QuantFull.UniformFieldMeasure
namespace Q484.Quant
variable {ι M : Type} [Fintype ι] [NormedField M] [CharZero M] [IsUltrametricDist M]
    {z : ι → M} {r d : ℕ} {E : ℝ}

/-- The norm argument in number_field_measure bounds the other integral
conjugates at the same point before removing the distinguished factor. -/
theorem n16_forward (h : IntegralMeasure z (d*r) E)
    (he : criticalExponent (Fintype.card ι) (d*r) < E) :
    FieldMeasure z r d E ∧ (IsAlgClosed M → Q484.QuantTheta.UniformFieldMeasure z r d E) := by
  have hp : 0 < E := lt_of_le_of_lt (by unfold criticalExponent; positivity) he
  obtain ⟨c,hc,lower⟩ := h
  have hf : FieldMeasure z r d E := number_field_measure z r d hp hc lower
  refine ⟨hf, ?_⟩
  intro closed
  letI : IsAlgClosed M := closed
  exact Q484.QuantTheta.uniformFieldMeasure hf
end Q484.Quant
