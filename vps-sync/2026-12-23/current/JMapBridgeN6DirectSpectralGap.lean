import JMapBridgeN6SpectralSmoothingOperator
import JMapBridgeN6EigenCurvatureGap
import JMapBridgeN6WeightedSpectrumGap
import JMapBridgeN6ZeroModeOrthogonalTransfer

namespace Q484.PackSeven
open MeasureTheory Filter Q484.Arch Q484.Smooth Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira, TeX 854–859. Use the core of n6SpectralSmoothingOperator.
Pass the returned w and vectors i = ιU (w i) to n6CoreProjectionResidual,
using closed and spectral below. Retain sections and basisRep for the same
finite span. The geometric core, adjoint and curvature, spectral basis with
smooth eigenlifts and growth, and actual zero-mode sections remain inputs. -/
theorem n6DirectSpectralGap {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (ιU : E →ₗᵢ[ℝ] U)
    (comm : ∀ i j u, D i (D j u) = D j (D i u))
    (c : ℝ) (M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (curvature : ∀ y : I → E, c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ)
    (denseU : DenseRange ιU)
    (b : HilbertBasis ℕ ℝ U) (e : ℕ → E) (lam : ℕ → ℝ)
    (he : ∀ n, ιU (e n) = b n)
    (eigen : ∀ n, (∑ i, A i (D i (e n))) = lam n • e n)
    (growth : Tendsto lam atTop atTop)
    {X Sec : Type*} [MeasurableSpace X] [AddCommGroup Sec] [Module ℝ Sec]
    (μ : Measure X) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ) (value : Sec →ₗ[ℝ] (X → ℂ))
    (zeroRep : ∀ n, lam n = 0 → ∃ sec : Sec, n6LpRep Jlp (ιU (e n)) (value sec)) :
    ∃ (m : ℕ) (w : Fin m → E) (sections : Fin m → Sec),
      (∀ j i, D j (w i) = 0) ∧
      (∀ i, n6LpRep Jlp (ιU (w i)) (value (sections i))) ∧
      ∀ u : E, (∀ i, ⟪ιU (w i), ιU u⟫_ℝ = 0) →
        ‖ιU u‖ ≤ (Real.sqrt (c * (M : ℝ)))⁻¹ * ‖n6CoreForm ιH (fun j => D j u)‖ := by
  classical
  let d : E →ₗ[ℝ] H := (n6GraphFormMap ιH).comp (LinearMap.pi D)
  have gap := n6EigenCurvatureGap D A ιH ιU comm c M adj curvature b e lam he eigen
  obtain ⟨nonneg, energy, kill, _⟩ := n6CoreEigenEnergy D A ιH ιU adj b e lam he eigen
  obtain ⟨m, w, indices, closed, dense⟩ :=
    n6FiniteZeroModes D A ιH ιU adj denseU b e lam he eigen growth
  have represented (i : Fin m) : ∃ sec : Sec, n6LpRep Jlp (ιU (w i)) (value sec) := by
    obtain ⟨n, hn, hw⟩ := indices i
    rw [hw]
    exact zeroRep n hn
  choose sections basisRep using represented
  refine ⟨m, w, sections, closed, basisRep, ?_⟩
  intro u orth
  have transfer := n6ZeroModeOrthogonalTransfer D A ιU adj w dense.1 u orth
  have allZero (n : ℕ) (hn : lam n = 0) : ⟪b n, ιU u⟫_ℝ = 0 := by
    rw [← he n]
    exact transfer (e n) (kill n hn)
  exact n6WeightedSpectrumGap d ιU b e he lam nonneg energy (c * (M : ℝ))
    (mul_pos hc (Nat.cast_pos.mpr hM)) gap u allZero

#print axioms n6DirectSpectralGap
end Q484.PackSeven
