import Q484.HeightGrid.ArchMass
import Q484.SignedFull.EtaActualScale

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor
open Q484.Scales Filter MvPolynomial
open scoped Classical

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem chosenFrameFixed (row col : J → I) (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    ∀ᶠ i in atTop,
      let ρ := smoothR (m i)
      (∀ x y, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) 1 ((shearPoly row col).adjugate x k) *
        ‖(samplePeriodMatrix I J U)⁻¹ k y‖ ≤ (2 : ℝ)^ρ) ∧
      (Fintype.card (Col I J) : ℝ) ≤ (2 : ℝ)^ρ ∧
      (fixedDegree row col r f a : ℝ) ≤ ρ ∧
      (frameDegree row col : ℝ) ≤ ρ ∧ (r:ℝ) ≤ ρ := by
  have dyadic (x : ℝ) : ∀ᶠ i in atTop, x ≤ (2:ℝ)^(smoothR (m i)) := by
    filter_upwards [(smooth_top.comp hm).eventually (eventually_ge_atTop (Real.logb 2 (max 1 x)))] with i hi
    exact (le_max_right 1 x).trans ((Real.rpow_logb (by norm_num : (0:ℝ) < 2)
      (by norm_num) (by positivity : 0 < max 1 x)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hi))
  filter_upwards [dyadic (frameBudget row col U 1),dyadic (Fintype.card (Col I J) : ℝ),
    (smooth_top.comp hm).eventually (eventually_ge_atTop (fixedDegree row col r f a : ℝ)),
    (smooth_top.comp hm).eventually (eventually_ge_atTop (frameDegree row col : ℝ)),
    (smooth_top.comp hm).eventually (eventually_ge_atTop (r:ℝ))] with i hf hc hd hfr hr
  exact ⟨fun x y => (frameBudget_bound row col U 1 le_rfl x y).trans hf,hc,hd,hfr,hr⟩

#print axioms chosenFrameFixed
end Q484.Signed.Direct
