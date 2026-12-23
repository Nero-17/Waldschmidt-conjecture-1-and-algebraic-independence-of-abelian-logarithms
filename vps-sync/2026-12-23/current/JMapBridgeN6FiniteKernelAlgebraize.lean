import JMapBridgeN6FiniteSectionSpan
import JMapBridgeN6KernelProjectionRange

namespace Q484.PackSeven
open Q484.Projection

/- N6Kodaira, TeX 854. Use this as algebraize in n6CoreGeometricOperator
with D := Dc, the same completions, Rep and value. Supply actual sections σ
and their representatives s, prove linear compatibility of Rep, and verify
proj and gap for the geometric projection on the smooth core. -/
theorem n6FiniteKernelAlgebraize {I E Hc Uc X Sec : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Hc] [InnerProductSpace ℝ Hc]
    [NormedAddCommGroup Uc] [InnerProductSpace ℝ Uc]
    [AddCommGroup Sec] [Module ℝ Sec] {m : ℕ}
    (D : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] Hc)
    (ιU : E →ₗᵢ[ℝ] Uc)
    (P : Uc →L[ℝ] Uc) (C : ℝ)
    (σ : Fin m → Sec) (s : Fin m → Uc)
    (value : Sec →ₗ[ℝ] (X → ℂ)) (Rep : Uc → (X → ℂ) → Prop)
    (zeroRep : Rep 0 0)
    (addRep : ∀ u v f g, Rep u f → Rep v g → Rep (u+v) (f+g))
    (smulRep : ∀ (a : ℝ) u f, Rep u f → Rep (a • u) (a • f))
    (basisRep : ∀ i, Rep (s i) (value (σ i)))
    (proj : ∀ u : E, P (ιU u) ∈ Submodule.span ℝ (Set.range s))
    (gap : ∀ u : E, ‖ιU u - P (ιU u)‖ ≤ C * ‖n6CoreForm ιH (fun i => D i u)‖) :
    ∀ v : Uc, WithLp.toLp 2 (v,(0 : Hc)) ∈ n6GraphS D ιH ιU →
      ∃ sec : Sec, Rep v (value sec) := by
  obtain ⟨closed, _, represent, _⟩ :=
    n6FiniteSectionSpan σ s value Rep zeroRep addRep smulRep basisRep
  exact n6KernelProjectionAlgebraize D ιH ιU P (Submodule.span ℝ (Set.range s))
    C gap closed proj Rep value represent

#print axioms n6FiniteKernelAlgebraize
end Q484.PackSeven
