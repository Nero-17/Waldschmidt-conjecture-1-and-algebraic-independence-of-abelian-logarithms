import Q484.HeightComplex.FactorModeMatrix
import Q484.HeightFull.TwistValue

namespace Q484.Height.ComplexFactor
open Q484.CompareFull
noncomputable section
variable {d m : ℕ} {I : Type} {K : I → Type}
  (e : AnalyticIndex K ≃ Fin d) (Λ η : ℤ × ℤ →+ ℂ)
  (b : I → Fin 2 → ℂ) (γ : ∀ i, K i → ℂ)

theorem matrix_mode_period (hΩ : (twistPeriods Λ η).det = twistTau)
    (w : BoundedFrequency d m) (i : I) (v : ℤ × ℤ) :
    let P := analyticMatrix e (twistPeriods Λ η) b γ
    Complex.exp (modeA P w e i * Λ v + modeB P w e i * η v) = 1 := by
  intro P
  have hu : IsUnit P.det := analytic_unit _ _ _ _ (by
    rw [hΩ]; exact isUnit_iff_ne_zero.mpr tau_ne)
  apply mode_period_all P w e hu i Λ η _ v
  intro r j
  have h := analytic_period e (twistPeriods Λ η) b γ i r j
  fin_cases r <;> exact h

theorem matrix_elliptic_period (hΩ : (twistPeriods Λ η).det = twistTau)
    (w : BoundedFrequency d m) (i : I) [Fintype (K i)] (v : ℤ × ℤ)
    (S : ℂ → ℂ) (hs : SigmaPeriods S Λ η) (s q : K i → ℂ) (z ζ : ℂ)
    (hne : ∀ j, frame S s q z j ≠ 0) :
    let P := analyticMatrix e (twistPeriods Λ η) b γ
    elliptic (modeA P w e i) (modeB P w e i) (modeH w e i) q
      (frame S s q (z + Λ v)) (z + Λ v) (ζ + η v) =
      elliptic (modeA P w e i) (modeB P w e i) (modeH w e i) q (frame S s q z) z ζ := by
  intro P
  exact elliptic_period hs s q _ _ _ _ _ _ hne (matrix_mode_period e Λ η b γ hΩ w i v)

end
end Q484.Height.ComplexFactor
