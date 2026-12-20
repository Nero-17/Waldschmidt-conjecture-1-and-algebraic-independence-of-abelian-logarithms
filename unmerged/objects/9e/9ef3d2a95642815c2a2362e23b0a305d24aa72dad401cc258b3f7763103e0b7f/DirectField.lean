import Q484.QuantFull.SimultaneousClear
import Q484.Quant.Reduction
namespace Q484.QuantTheta
open Q484.Quant MvPolynomial
variable {ι M : Type} [Fintype ι] [NormedField M] [CharZero M] [IsAlgClosed M]
    [IsUltrametricDist M] {l : ι → M} {r d : ℕ} {E : ℝ}

theorem directFieldMeasure (measure : FieldMeasure l r d E) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K]
        (σ : K →+* M), Module.finrank ℚ K ≤ d →
      ∀ (f : MvPolynomial ι K) (H : ℝ), f ≠ 0 → f.totalDegree ≤ r → 2 ≤ H →
        (∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) →
        0 < ‖eval l (MvPolynomial.map σ f)‖ ∧
        -Real.log ‖eval l (MvPolynomial.map σ f)‖ ≤ (2 : ℝ) ^ (A * Real.log H ^ E) := by
  classical
  obtain ⟨A,hA,apply⟩ := measure
  refine ⟨A,hA,?_⟩
  intro K _ _ _ σ hd f H hf hr hH hw
  let L := AlgebraicClosure ℚ
  let i : K →ₐ[ℚ] L := IsAlgClosed.lift
  letI : Algebra K L := i.toAlgebra
  letI : Algebra K M := σ.toAlgebra
  letI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq (fun q => (i.commutes q).symm)
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let e : L →ₐ[K] M := IsAlgClosed.lift
  let ec : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  letI := Fintype.ofFinite (K →ₐ[ℚ] L)
  have eqn : e.toRingHom.comp i.toRingHom = σ := by
    ext a
    exact e.commutes a
  rw [← eqn]
  exact apply e.toRingHom ec.toRingHom i hd f H hf hr hH hw

#print axioms directFieldMeasure
end Q484.QuantTheta
