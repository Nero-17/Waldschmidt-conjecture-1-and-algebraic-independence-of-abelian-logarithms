import Q484.QuantFull.UniformFieldMeasure
namespace Q484.QuantTheta
open Q484.Quant MvPolynomial

theorem n16Reverse {ι M : Type} [Fintype ι] [NormedField M] [CharZero M]
    [IsUltrametricDist M] [IsAlgClosed M] {z : ι → M} {r d : ℕ} {E : ℝ}
    (measure : FieldMeasure z r d E) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* M), Module.finrank ℚ K ≤ d →
      ∀ (f : MvPolynomial ι K) (H : ℝ), f ≠ 0 → f.totalDegree ≤ r → 2 ≤ H →
      (∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) →
      eval z (MvPolynomial.map σ f) ≠ 0 ∧
      -Real.log ‖eval z (MvPolynomial.map σ f)‖ ≤ (2 : ℝ) ^ (A * Real.log H ^ E) := by
  obtain ⟨A,hA,h⟩ := uniformFieldMeasure measure
  refine ⟨A,hA,?_⟩
  intro K _ _ σ hK f H hf hr hH hc
  obtain ⟨hp,hl⟩ := h σ hK f H hf hr hH hc
  exact ⟨norm_pos_iff.mp hp,hl⟩

end Q484.QuantTheta
