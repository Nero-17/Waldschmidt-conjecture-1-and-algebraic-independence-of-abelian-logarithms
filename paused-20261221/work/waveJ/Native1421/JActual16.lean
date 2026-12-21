import Q484.QuantFull.UniformFieldMeasure
namespace Q484.QuantTheta
open Q484.Quant MvPolynomial
variable {ι M : Type} [Fintype ι] [NormedField M] [CharZero M]
  [IsUltrametricDist M] {l : ι → M} {r d : ℕ} {E : ℝ}
theorem actual16CommonConstant [IsAlgClosed M] (h : FieldMeasure l r d E) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (d' r' : ℕ), d' ≤ d → r' ≤ r →
      ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* M),
        Module.finrank ℚ K ≤ d' →
      ∀ (f : MvPolynomial ι K) (H : ℝ),
        f ≠ 0 → f.totalDegree ≤ r' → 2 ≤ H →
        (∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) →
        0 < ‖eval l (MvPolynomial.map σ f)‖ ∧
        -Real.log ‖eval l (MvPolynomial.map σ f)‖ ≤
          (2 : ℝ) ^ (A * Real.log H ^ E) := by
  obtain ⟨A, hA, hbound⟩ := uniformFieldMeasure_iff.mpr h
  refine ⟨A, hA, ?_⟩
  intro d' r' hd hr K _ _ σ hK f H hf hdeg hH hcoeff
  exact hbound σ (hK.trans hd) f H hf (hdeg.trans hr) hH hcoeff
end Q484.QuantTheta
