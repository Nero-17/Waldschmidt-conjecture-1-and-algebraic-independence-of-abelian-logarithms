import Q484.QuantFull.DirectField
namespace Q484.QuantTheta
open Q484.Quant MvPolynomial
variable {ι M : Type} [Fintype ι] [NormedField M] [CharZero M] [IsAlgClosed M]
    [IsUltrametricDist M] {l : ι → M} {r d : ℕ} {E : ℝ}

theorem familyMeasure (measure : FieldMeasure l r d E) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {K J : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [Fintype J],
      Module.finrank ℚ K ≤ d →
      ∀ (f : J → MvPolynomial ι K) (H : ℝ), 2 ≤ H → (∀ j, (f j).totalDegree ≤ r) →
        (∀ j m, m ∈ (f j).support → WeilHeightLE ((f j).coeff m) H d) →
      ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ H ^ (d * ∑ j, (f j).support.card) ∧
      ∀ j, let g := C (D : K) * f j
           g.totalDegree ≤ r ∧ (∀ m, IsIntegral ℤ (g.coeff m)) ∧
           (∀ (σ : K →+* ℂ) m, ‖σ (g.coeff m)‖ ≤ (D : ℝ) * H ^ d) ∧
           (∀ (σ : K →+* M) (x : ι → M) {R : ℝ}, 1 ≤ R → (∀ i, ‖x i‖ ≤ R) →
             ‖eval x (MvPolynomial.map σ g)‖ ≤ R ^ r) ∧
           ∀ (σ : K →+* M), f j ≠ 0 →
             0 < ‖eval l (MvPolynomial.map σ (f j))‖ ∧
             -Real.log ‖eval l (MvPolynomial.map σ (f j))‖ ≤ (2 : ℝ) ^ (A * Real.log H ^ E) := by
  obtain ⟨A,hA,apply⟩ := directFieldMeasure measure
  refine ⟨A,hA,?_⟩
  intro K J _ _ _ _ hd f H hH hr hw
  obtain ⟨D,hD,hsize,all⟩ := simultaneousClear f (by linarith : 1 ≤ H) hr hw
  refine ⟨D,hD,hsize,?_⟩
  intro j g
  obtain ⟨hg,hi,hc,hb⟩ := all j
  exact ⟨hg,hi,hc,fun σ x _ hR hx => hb σ x hR hx,
    fun σ hn => apply σ hd (f j) H hn (hr j) hH (hw j)⟩

#print axioms familyMeasure
end Q484.QuantTheta
