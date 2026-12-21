import JPackSevenInversePhase
import JPackSevenJetDeriv
import Mathlib.Analysis.Fourier.AddCircleMulti
open UnitAddTorus
namespace Q484.PackSeven

theorem torus_series_pullback {d : ℕ}
    (f : C(UnitAddTorus (Fin d), ℂ)) (c : (Fin d → ℤ) → ℂ)
    (πx : (Fin d → ℝ) → UnitAddTorus (Fin d))
    (hc : ∀ u, mFourierCoeff f u = c u)
    (hp : ∀ u x, mFourier u (πx x) = inversePhase u x)
    (hs : Summable (fun u => ‖c u‖)) :
    inverseSeries c = fun x => f (πx x) := by
  have hm : Summable (mFourierCoeff f) := by
    rw [show mFourierCoeff f = c from funext hc]
    exact hs.of_norm
  funext x
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hm (πx x)
  simp only [hc, hp, smul_eq_mul] at h
  exact h.tsum_eq

end Q484.PackSeven
