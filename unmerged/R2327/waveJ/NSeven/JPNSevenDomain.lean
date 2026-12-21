import JMNSevenDomain
import JPNSevenRadius
open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
theorem jpNSeven_local_log_unique
    {K L : Type} [Field K] [NontriviallyNormedField L] [CompleteSpace L]
    [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A) {d : ℕ}
    (C : E.parameters (Fin d)) (e : (Fin d → L) → E.ambientPoints L)
    (B : ℝ) (hb : ∀ᶠ z in 𝓝 (0 : Fin d → L), ‖E.ambientCoord C (e z) - z‖ ≤ B * ‖z‖ ^ 2)
    (han : AnalyticAt L (E.ambientCoord C ∘ e) 0) :
    ∃ g : (Fin d → L) → (Fin d → L),
      HasStrictFDerivAt g (ContinuousLinearMap.id L (Fin d → L))
        (E.ambientCoord C (e 0)) ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → L), g (E.ambientCoord C (e z)) = z) ∧
      (∀ᶠ y in 𝓝 (E.ambientCoord C (e 0)), E.ambientCoord C (e (g y)) = y) ∧
      ∀ h : (Fin d → L) → (Fin d → L),
        (∀ᶠ z in 𝓝 (0 : Fin d → L), h (E.ambientCoord C (e z)) = z) →
        (∀ᶠ y in 𝓝 (E.ambientCoord C (e 0)), h y = g y) ∧
        HasStrictFDerivAt h (ContinuousLinearMap.id L (Fin d → L))
          (E.ambientCoord C (e 0)) := by
  have hd := Q484.AddGauss.n7_quad_identity_deriv (K := L) (E.ambientCoord C ∘ e) B hb
  have hs := han.hasStrictFDerivAt
  rw [hd.fderiv] at hs
  have hi : HasStrictFDerivAt (E.ambientCoord C ∘ e)
      (ContinuousLinearEquiv.refl L (Fin d → L) :
        (Fin d → L) →L[L] (Fin d → L)) 0 := hs
  refine ⟨hi.localInverse _ _ _, hi.to_localInverse,
    hi.eventually_left_inverse, hi.eventually_right_inverse, ?_⟩
  intro h hh
  exact ⟨hi.localInverse_unique (g := h) hh,
    hi.to_local_left_inverse (g := h) hh⟩
end Q484.Main
