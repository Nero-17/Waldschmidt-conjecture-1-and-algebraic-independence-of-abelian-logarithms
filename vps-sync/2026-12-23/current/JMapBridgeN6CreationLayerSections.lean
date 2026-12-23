import JMapBridgeN6CreationSeedSections
import JMapBridgeN6CreationVacuum
import JMapBridgeN6CreationFiltration

open MeasureTheory
open scoped InnerProductSpace
namespace Q484.PackSeven

/- N6Kodaira, TeX 854–868. Use the third clause as closedSec in
   n6BlockHarmonicJet for blocks = n6CreationLayer A B. Supply the actual
   seed vectors w, their sections σ, annihilation and basisRep in the
   same Jlp, and the geometric adjoint identity. The geometric stability,
   curvature and approximation inputs remain at the parent call. -/
theorem n6CreationLayerSections {I E U X Sec : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [MeasurableSpace X] [AddCommGroup Sec] [Module ℝ Sec]
    (D A : I → E →ₗ[ℝ] E) (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (μ : Measure X) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ)
    (value : Sec →ₗ[ℝ] (X → ℂ)) {m : ℕ} (w : Fin m → E) (σ : Fin m → Sec)
    (annihilation : ∀ j i, D j (w i) = 0)
    (basisRep : ∀ i, n6LpRep Jlp (ιU (w i)) (value (σ i))) :
    let B := Submodule.span ℝ (Set.range w)
    FiniteDimensional ℝ B ∧ (∀ j, ∀ u ∈ B, D j u = 0) ∧
      ∀ n, ∀ v ∈ n6CreationLayer A B n, (∀ j, D j v = 0) →
        ∃ sec : Sec, n6LpRep Jlp (ιU v) (value sec) := by
  intro B
  obtain ⟨finite,seed⟩ := n6CreationSeedSections D ιU μ Jlp value w σ annihilation basisRep
  have closed : ∀ j, ∀ u ∈ B, D j u = 0 := fun j u hu => (seed u hu).1 j
  refine ⟨finite,closed,?_⟩
  intro n v hv dv
  have mem : v ∈ B := n6CreationVacuumLayers D A adj B closed (n6CreationLayer A B)
    (n6CreationLayer_zero A B) (n6CreationLayer_succ A B) n v hv dv
  exact (seed v mem).2

#print axioms n6CreationLayerSections
end Q484.PackSeven
