import JMapBridgeN6ClosedCoreWeakSpan
import JMapBridgeN6WeakKernelSampling
import JMapBridgeN6KernelGramIndependence
import JMapBridgeN6WeakKernelExhaustion
import JMapBridgeN6LpSectionSpan

namespace Q484.PackSeven
open MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 2000000

/- N6Kodaira: pass these two conclusions as first and sections to
n6WeakHarmonicJet with D = Dc, A = Ac and the same Jlp and value.
Supply closed core lifts w of actual sections σ with basisRep, the Gram
bound dom and the reconstruction estimate on the first-order weak kernel.
The shifted equation still needs its own regularity argument. -/
theorem n6SampledKernelSections {I E U X Sec : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [MeasurableSpace X] [AddCommGroup Sec] [Module ℝ Sec]
    (D A : I → E →ₗ[ℝ] E) (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (denseU : DenseRange ιU)
    (μ : Measure X) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ) (value : Sec →ₗ[ℝ] (X → ℂ))
    {m : ℕ} (w : Fin m → E) (σ : Fin m → Sec)
    (closed : ∀ j i, D j (w i) = 0)
    (basisRep : ∀ i, n6LpRep Jlp (ιU (w i)) (value (σ i)))
    (dom : ∀ i, (∑ j ∈ Finset.univ.erase i, |⟪ιU (w i), ιU (w j)⟫_ℝ|) <
      ‖ιU (w i)‖ ^ 2)
    (S : U →ₗ[ℝ] (Fin m → ℝ)) (R : (Fin m → ℝ) →ₗ[ℝ] U)
    (q : ℝ) (hq : q < 1)
    (estimate : ∀ z ∈ (Submodule.span ℝ (Set.range fun p : I × E => ιU (A p.1 p.2)))ᗮ,
      ‖z - R (S z)‖ ≤ q * ‖z‖) :
    (∀ x : U, (∀ i v, ⟪x, ιU (A i v)⟫_ℝ = 0) →
      ∃ u : E, ∀ v : E, ⟪x, ιU v⟫_ℝ = ⟪ιU u, ιU v⟫_ℝ) ∧
    (∀ u : E, (∀ i, D i u = 0) → ∃ sec : Sec, n6LpRep Jlp (ιU u) (value sec)) := by
  let Z := (Submodule.span ℝ (Set.range fun p : I × E => ιU (A p.1 p.2)))ᗮ
  let b := fun i => ιU (w i)
  have weak := n6ClosedCoreWeakSpan D A ιU adj denseU
  have sample := n6WeakKernelSampling Z S R q hq estimate
  letI : FiniteDimensional ℝ Z := sample.2.2.1
  have hb := Q484.Projection.n6KernelGramIndependence b dom
  have hZ : ∀ i, b i ∈ Z := fun i => (weak.2 (w i)).mpr (fun j => closed j i)
  obtain ⟨eq, coords⟩ := n6WeakKernelExhaustion Z m sample.2.2.2 b hb hZ
  constructor
  · intro x hx
    obtain ⟨c,hc⟩ := coords x ((weak.1 x).mpr hx)
    refine ⟨∑ i, c i • w i, fun v => ?_⟩
    have lift : ιU (∑ i, c i • w i) = x := by
      simpa only [map_sum, map_smul, b] using hc
    rw [lift]
  · intro u hu
    have mem : ιU u ∈ Z := (weak.2 u).mpr hu
    rw [eq] at mem
    exact (n6LpSectionSpan Jlp σ b value basisRep).2.2.1 (ιU u) mem

#print axioms n6SampledKernelSections
end Q484.PackSeven
