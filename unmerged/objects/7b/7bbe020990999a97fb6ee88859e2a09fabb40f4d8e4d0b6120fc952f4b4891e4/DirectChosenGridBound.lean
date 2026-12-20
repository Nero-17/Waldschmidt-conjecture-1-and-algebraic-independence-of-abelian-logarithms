import Q484.HeightFull.ChosenGridNorm
import Q484.SignedFull.DirectChosenFrameNodes

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightGrid.Direct Q484.Height Q484.Crystal Q484.Readout
open Q484.Criterion Q484.Tensor Q484.Scales Filter MvPolynomial
open scoped Classical
set_option maxHeartbeats 1400000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem chosenGridBound_pow (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (D₁ : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, L ≤ m^D₁ → chosenGridBound r U f a L ≤ (2:ℝ)^m := by
  let A := nodeMass (Algebra.ofId ℚ ℂ) 1 f / ‖aeval (fun j => (a j : ℂ)) f‖ *
    ‖markedSample r U (fun j => (a j : ℂ))‖
  filter_upwards [gridPolyAbsorb ((gridFrameNorm U)^(2*r)) D₁ (2*r),
    gridPolyAbsorb A D₁ f.totalDegree,gridPolyAbsorb 1 D₁ 0] with m h₁ h₂ h₃
  intro L hL
  have h₀ : 1 ≤ (2:ℝ)^m/3 := by simpa using h₃ L hL
  unfold chosenGridBound
  rw [mul_pow]
  have ha : nodeMass (Algebra.ofId ℚ ℂ) 1 f * (L:ℝ)^f.totalDegree /
      ‖aeval (fun j => (a j : ℂ)) f‖ * ‖markedSample r U (fun j => (a j : ℂ))‖ ≤ (2:ℝ)^m/3 := by
    convert h₂ L hL using 1
    unfold A
    ring
  exact (add_le_add (add_le_add (h₁ L hL) ha) h₀).trans (by linarith)

theorem chosenGridBound_scale (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (D₁ : ℕ)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) {e : ℝ} (he : 0 < e) (b : ℝ) :
    ∀ᶠ i in atTop, ∀ L : ℕ, L ≤ seq i ^ D₁ →
      chosenGridBound r U f a L ≤ (2:ℝ)^((seq i:ℝ)*(Δ i:ℝ)^e*(smoothR (seq i))^b) := by
  filter_upwards [scale.m_top.eventually (chosenGridBound_pow r U f a D₁),
    (scale.R_D (-b) he).def zero_lt_one] with i fit hρ
  intro L hL
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (smoothR_pos _) _),abs_of_nonneg (by positivity)] at hρ
  have hD : 1 ≤ (Δ i:ℝ)^e * (smoothR (seq i))^b := by
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos (smoothR_pos _) _),one_div,← Real.rpow_neg (smoothR_pos _).le]
    exact hρ
  refine (fit L hL).trans ?_
  rw [← Real.rpow_natCast, mul_assoc]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_mul_of_one_le_right (by positivity) hD)

#print axioms chosenGridBound_scale
end Q484.Signed.Direct
