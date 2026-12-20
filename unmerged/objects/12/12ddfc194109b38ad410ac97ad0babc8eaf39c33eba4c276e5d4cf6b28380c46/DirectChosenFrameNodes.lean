import Q484.SignedFull.DirectGridTensorAbsorb
import Q484.SignedFull.DirectChosenFrameFixed

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor
open Q484.Scales Filter MvPolynomial
open scoped Classical

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem chosenFrameNodes (row col : J → I) (U : Matrix (Fin 2) (Fin 2) ℂ)
    {m D : ℕ → ℕ} (scale : PaperScale m D) (b : ℕ)
    {e : ℝ} (he : 0 < e) (loss : ℝ) :
    ∀ᶠ i in atTop,
      let P₀ := (m i:ℝ)*(D i:ℝ)^e
      let ρ := smoothR (m i)
      ∀ (L : ℕ), 1 ≤ L → L ≤ m i ^ b →
        ∀ x y, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate x k) *
          ‖(samplePeriodMatrix I J U)⁻¹ k y‖ ≤ (2 : ℝ)^(P₀ * ρ^loss) := by
  filter_upwards [scale.m_top.eventually
    (gridPolyAbsorb (frameBudget row col U 1) b (frameDegree row col)),
    (scale.R_D (-loss) he).def zero_lt_one] with i fit hρ
  intro P₀ ρ L hl hu x y
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (smoothR_pos _) _),abs_of_nonneg (by positivity)] at hρ
  have hρ₀ : 0 < ρ := smoothR_pos _
  have hD : 1 ≤ (D i:ℝ)^e * ρ^loss := by
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos hρ₀ _),one_div,← Real.rpow_neg hρ₀.le]
    exact hρ
  have hf := fit L hu
  have h : frameBudget row col U L ≤ (2:ℝ)^(m i)/3 := by
    simpa only [frameBudget,Nat.cast_one,one_pow,mul_one] using hf
  refine (frameBudget_bound row col U L hl x y).trans (h.trans ?_)
  refine (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 3)).trans ?_
  unfold P₀
  rw [← Real.rpow_natCast, mul_assoc]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_mul_of_one_le_right (by positivity) hD)

#print axioms chosenFrameNodes
end Q484.Signed.Direct
