import Q484.QuantFull.DirectField

namespace Q484.QuantTheta
open Q484.Quant MvPolynomial

variable {ι M : Type} [Fintype ι] [NormedField M] [CharZero M]
    [IsUltrametricDist M] {l : ι → M} {r d : ℕ} {E : ℝ}

/-- One constant works for every number field of degree at most d and every embedding. -/
def UniformFieldMeasure (z : ι → M) (r d : ℕ) (E : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* M), Module.finrank ℚ K ≤ d →
    ∀ (f : MvPolynomial ι K) (H : ℝ), f ≠ 0 → f.totalDegree ≤ r → 2 ≤ H →
      (∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) →
      0 < ‖eval z (MvPolynomial.map σ f)‖ ∧
      -Real.log ‖eval z (MvPolynomial.map σ f)‖ ≤ (2 : ℝ) ^ (A * Real.log H ^ E)

theorem uniformFieldMeasure [IsAlgClosed M] (measure : FieldMeasure l r d E) :
    UniformFieldMeasure l r d E := by
  obtain ⟨A,hA,h⟩ := directFieldMeasure measure
  refine ⟨A,hA,?_⟩
  intro K _ _ σ
  exact h σ

theorem UniformFieldMeasure.toFieldMeasure (measure : UniformFieldMeasure l r d E) :
    FieldMeasure l r d E := by
  obtain ⟨A,hA,h⟩ := measure
  refine ⟨A,hA,?_⟩
  intro K L _ _ _ _ _ _ _ e _ i
  letI : NumberField K := ⟨inferInstance, inferInstance⟩
  exact h (e.comp i.toRingHom)

theorem uniformFieldMeasure_iff [IsAlgClosed M] :
    UniformFieldMeasure l r d E ↔ FieldMeasure l r d E :=
  ⟨UniformFieldMeasure.toFieldMeasure, uniformFieldMeasure⟩

#print axioms uniformFieldMeasure_iff
end Q484.QuantTheta
