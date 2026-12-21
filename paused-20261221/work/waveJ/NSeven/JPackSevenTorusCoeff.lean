import JPackSevenCubeCut
import JPackSevenTorusSeries
open UnitAddTorus MeasureTheory
namespace Q484.PackSeven
noncomputable section

def torusPoint {d : ℕ} (x : Fin d → ℝ) : UnitAddTorus (Fin d) := fun i => ↑(x i)

theorem torus_phase {d : ℕ} (u : Fin d → ℤ) (x : Fin d → ℝ) :
    mFourier u (torusPoint x) = inversePhase u x := by
  change (∏ j, fourier (u j) (x j : AddCircle (1 : ℝ))) = _
  unfold inversePhase
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_coe_apply]
  unfold phase frequency
  simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_one, div_one]
  congr 1
  ring

theorem torus_coeff {d : ℕ} (f : C(UnitAddTorus (Fin d), ℂ))
    (F G : (Fin d → ℝ) → ℂ) (hf : ∀ x, f (torusPoint x) = F x * G x)
    (u : Fin d → ℤ) : mFourierCoeff f u = cubeCoefficient F G u := by
  rw [mFourierCoeff_eq_integral f u (fun _ => 0)]
  simp only [zero_add]
  unfold cubeCoefficient
  have hbox : {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin d => Set.Ioc (0 : ℝ) 1) := by
    ext x
    simp [Set.mem_pi]
  have hvol : (volume : Measure (Fin d → ℝ)) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := rfl
  rw [← Measure.restrict_pi_pi, hbox, hvol]
  apply integral_congr_ae
  filter_upwards with x
  change mFourier (-u) (torusPoint x) • f (torusPoint x) = _
  rw [torus_phase, hf, smul_eq_mul, mul_comm]
  simp only [inversePhase, neg_neg]

end
end Q484.PackSeven
