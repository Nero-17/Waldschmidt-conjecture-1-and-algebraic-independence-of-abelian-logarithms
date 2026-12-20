import Q484.SingleCrystal.ChainResidueCoord
import Q484.SingleCrystal.ChainResiduePeriodic

namespace Q484.JointCrystal
open MeasureTheory Set Q484.Height.FW

theorem chainResidueBasis (P : Periods) (G : ℂ → ℂ) (c : ℂ)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 G (c + x • P.a + y • P.b))
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, G (c + x • P.a + P.b) = G (c + x • P.a))
    (ha : ∀ y ∈ Icc (0 : ℝ) 1, G (c + P.a + y • P.b) = G (c + y • P.b)) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      (fderiv ℝ G (c + x • P.a + y • P.b) 1 +
        Complex.I * fderiv ℝ G (c + x • P.a + y • P.b) Complex.I)) = 0 := by
  let α := ((residueCoord P 1).1 : ℂ) + Complex.I * (residueCoord P Complex.I).1
  let β := ((residueCoord P 1).2 : ℂ) + Complex.I * (residueCoord P Complex.I).2
  have basis (D : ℂ →L[ℝ] ℂ) : D 1 + Complex.I * D Complex.I = α * D P.a + β * D P.b := by
    have expand (w : ℂ) : D w = (residueCoord P w).1 * D P.a + (residueCoord P w).2 * D P.b := by
      have hw : (residueCoord P w).1 • P.a + (residueCoord P w).2 • P.b = w := by
        rw [Complex.real_smul, Complex.real_smul, ← residueCoord_symm,
          ContinuousLinearEquiv.symm_apply_apply]
      exact (congrArg D hw.symm).trans (by rw [map_add, map_smul, map_smul,
        Complex.real_smul, Complex.real_smul])
    rw [expand 1, expand Complex.I]
    dsimp [α, β]
    ring
  refine (intervalIntegral.integral_congr (g := fun x => α *
    ∫ y in (0 : ℝ)..1, fderiv ℝ G (c + x • P.a + y • P.b) P.a) ?_).trans ?_
  · rw [uIcc_of_le zero_le_one]
    intro x hx
    have cont (w : ℂ) : ContinuousOn (fun y : ℝ => fderiv ℝ G (c + x • P.a + y • P.b) w)
        (Icc 0 1) := by
      intro y hy
      have hc : ContinuousAt (fun t : ℝ => c + x • P.a + t • P.b) y := by fun_prop
      exact (((h x hx y hy).continuousAt_fderiv one_ne_zero |>.comp
        (f := fun t : ℝ => c + x • P.a + t • P.b) hc).clm_apply continuousAt_const).continuousWithinAt
    simp only [basis]
    rw [intervalIntegral.integral_add
      ((continuousOn_const.mul (cont P.a)).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul (cont P.b)).intervalIntegrable_of_Icc zero_le_one),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      chainResidueSegment G _ _ (h x hx) (hb x hx), mul_zero, add_zero]
  · rw [intervalIntegral.integral_const_mul, (chainResiduePeriodic G P.a P.b c h hb ha).2, mul_zero]

#print axioms chainResidueBasis
end Q484.JointCrystal
