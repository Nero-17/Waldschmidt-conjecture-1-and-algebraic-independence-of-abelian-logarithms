import Q484.Main.ReceivingBound
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false

theorem jmNSeven_local_log
    {K L : Type} [Field K] [NontriviallyNormedField L] [CompleteSpace L]
    [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A) {d : ℕ}
    (C : E.parameters (Fin d)) (e : (Fin d → L) → E.ambientPoints L)
    (hd : HasFDerivAt (E.ambientCoord C ∘ e) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : AnalyticAt L (E.ambientCoord C ∘ e) 0) :
    ∃ g : (Fin d → L) → (Fin d → L),
      ContinuousAt g (E.ambientCoord C (e 0)) ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → L), (g ∘ E.ambientCoord C) (e z) = z) ∧
      (∀ᶠ y in 𝓝 (E.ambientCoord C (e 0)), E.ambientCoord C (e (g y)) = y) := by
  have hs := han.hasStrictFDerivAt
  rw [hd.fderiv] at hs
  have hi : HasStrictFDerivAt (E.ambientCoord C ∘ e)
      (ContinuousLinearEquiv.refl L (Fin d → L) : (Fin d → L) →L[L] (Fin d → L)) 0 := hs
  exact ⟨hi.localInverse _ _ _, hi.localInverse_continuousAt,
    hi.eventually_left_inverse, hi.eventually_right_inverse⟩

end Q484.Main
