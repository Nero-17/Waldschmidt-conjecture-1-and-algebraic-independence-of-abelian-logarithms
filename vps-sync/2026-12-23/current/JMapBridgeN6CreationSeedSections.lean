import JMapBridgeN6LpSectionSpan

open MeasureTheory
namespace Q484.PackSeven

/- N6Kodaira, TeX 854. At n6BlockHarmonicJet this gives finite and
closedSec on the seed block. Supply the actual w, σ, annihilation and
basisRep from the chosen geometric sections. The creation blocks still
require the commutation identities and the approximation argument. -/
theorem n6CreationSeedSections {I E U X Sec : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [MeasurableSpace X] [AddCommGroup Sec] [Module ℝ Sec]
    (D : I → E →ₗ[ℝ] E) (ιU : E →ₗᵢ[ℝ] U)
    (μ : Measure X) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ)
    (value : Sec →ₗ[ℝ] (X → ℂ)) {m : ℕ} (w : Fin m → E) (σ : Fin m → Sec)
    (annihilation : ∀ j i, D j (w i) = 0)
    (basisRep : ∀ i, n6LpRep Jlp (ιU (w i)) (value (σ i))) :
    let B := Submodule.span ℝ (Set.range w)
    FiniteDimensional ℝ B ∧ ∀ u ∈ B, (∀ j, D j u = 0) ∧
      ∃ sec : Sec, n6LpRep Jlp (ιU u) (value sec) := by
  intro B
  let s : Fin m → U := fun i => ιU (w i)
  let L := Submodule.span ℝ (Set.range s)
  have image : B ≤ L.comap ιU.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ιU (w i) ∈ L
    exact Submodule.subset_span (show ιU (w i) ∈ Set.range s from ⟨i, rfl⟩)
  have killed (j : I) : B ≤ LinearMap.ker (D j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (annihilation j i)
  refine ⟨Module.Finite.span_of_finite ℝ (Set.finite_range w), ?_⟩
  intro u hu
  refine ⟨fun j => LinearMap.mem_ker.mp (killed j hu), ?_⟩
  exact (n6LpSectionSpan Jlp σ s value basisRep).2.2.1 (ιU u) (image hu)

#print axioms n6CreationSeedSections
end Q484.PackSeven
