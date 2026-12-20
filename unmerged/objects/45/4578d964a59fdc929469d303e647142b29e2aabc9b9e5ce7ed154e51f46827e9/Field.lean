import Q484.QuantFull.UniformFieldMeasure

namespace Q484.QuantTheta
open Q484.Quant MvPolynomial
open scoped Classical

/-- The primitive polynomial formula for absolute height supplies every
complex embedding required by the denominator and norm estimates. -/
theorem weilHeightOfComplexRoots {K : Type} [Field K] [NumberField K]
    {x : K} {H : ℝ} {d : ℕ} (p : Polynomial ℤ) (a : ℕ)
    (hi : Irreducible p) (hd : p.natDegree ≤ d) (ha : 0 < a)
    (hl : p.leadingCoeff = (a : ℤ)) (hx : Polynomial.aeval x p = 0)
    (hb : (a : ℝ) * ∏ z ∈ (p.map (algebraMap ℤ ℂ)).roots.toFinset,
      max ‖z‖ 1 ≤ H ^ p.natDegree) : WeilHeightLE x H d := by
  refine ⟨p, a, _, hi, hd, ha, hl, hx, ?_, hb⟩
  intro σ
  have hn : p.map (algebraMap ℤ ℂ) ≠ 0 := by
    intro he
    exact hi.ne_zero (Polynomial.map_injective (algebraMap ℤ ℂ)
      (FaithfulSMul.algebraMap_injective ℤ ℂ) (he.trans (Polynomial.map_zero _).symm))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot,
    Polynomial.eval_map]
  let τ : K →ₐ[ℤ] ℂ := { σ with commutes' := fun n => by simp }
  change Polynomial.aeval (τ x) p = 0
  rw [Polynomial.aeval_algHom_apply, hx, map_zero]

/-- Apply the integer estimate at exactly the norm degree, directly
from a primitive polynomial height bound for each nonzero coefficient. -/
theorem fieldEstimateOfComplexRoots {ι M : Type} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [NormedField M] [CharZero M] [IsUltrametricDist M]
    [IsAlgClosed M] {z : ι → M} {r d : ℕ} {E : ℝ}
    (measure : IntegralMeasure z (d * r) E) (hE : 0 < E) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* M), Module.finrank ℚ K ≤ d →
      ∀ (f : MvPolynomial ι K) (H : ℝ), f ≠ 0 → f.totalDegree ≤ r → 2 ≤ H →
      (∀ m ∈ f.support, ∃ (p : Polynomial ℤ) (a : ℕ), Irreducible p ∧
        p.natDegree ≤ d ∧ 0 < a ∧ p.leadingCoeff = (a : ℤ) ∧
        Polynomial.aeval (f.coeff m) p = 0 ∧
        (a : ℝ) * ∏ z ∈ (p.map (algebraMap ℤ ℂ)).roots.toFinset,
          max ‖z‖ 1 ≤ H ^ p.natDegree) →
      0 < ‖eval z (MvPolynomial.map σ f)‖ ∧
      -Real.log ‖eval z (MvPolynomial.map σ f)‖ ≤ (2 : ℝ) ^ (A * Real.log H ^ E) := by
  obtain ⟨A, hA, bound⟩ := uniformFieldMeasure (r := r) (d := d)
    (IntegralMeasure.toField measure hE)
  refine ⟨A, hA, ?_⟩
  intro K _ _ σ hK f H hf hr hH h
  apply bound σ hK f H hf hr hH
  intro m hm
  obtain ⟨p, a, hi, hd, ha, hl, hx, hb⟩ := h m hm
  exact weilHeightOfComplexRoots p a hi hd ha hl hx hb

end Q484.QuantTheta

