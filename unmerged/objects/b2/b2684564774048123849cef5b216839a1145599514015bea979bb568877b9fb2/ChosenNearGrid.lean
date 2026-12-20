import Q484.HeightFull.ChosenNear
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
variable {F V I J X Y : Type} [Field F] [CharZero F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]
  [Fintype X] [Fintype Y] [Fintype (F →ₐ[ℚ] ℂ)]

theorem chosenNearGrid (row col : J → I) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (r : ℕ) (s : Finset V)
    (P : V → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (L b m : ℕ) (H C D η tolerance : ℝ)
    (hmass : ∀ v ∈ s, ∀ (σ : F →ₐ[ℚ] ℂ) i j, ∑ w, nodeMass σ 1 (P v i j w) ≤ (2:ℝ)^H)
    (hL : 1 ≤ L)
    (hc : (Fintype.card (Col I J) : ℝ) * frameBudget row col U 1 ≤ (2:ℝ)^C)
    (hd : (2:ℝ)^(-D) ≤ η - tolerance)
    (room : H + b*Real.logb 2 L + (C + (frameDegree row col:ℝ)*Real.logb 2 L) * (2*r:ℕ) + D ≤ ((m^4:ℕ):ℝ)) :
    jetBudget r s P L b * ((Fintype.card (Col I J) : ℝ)^(2*r) *
      (frameBudget row col U L)^(2*r) * ((2:ℝ)^(m^4))⁻¹) ≤ η - tolerance := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have hframe : (Fintype.card (Col I J) : ℝ) * frameBudget row col U L ≤
      (2:ℝ)^(C + (frameDegree row col:ℝ)*Real.logb 2 L) := by
    rw [Real.rpow_add h2,mul_comm (frameDegree row col:ℝ),Real.rpow_mul h2.le,
      Real.rpow_logb h2 (by norm_num) (by exact_mod_cast (show 0 < L by omega)),Real.rpow_natCast]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    simp only [frameBudget,Nat.cast_one,one_pow,mul_one,mul_assoc,le_refl]
  have fn := frameBudget_nonneg row col U L
  rw [← mul_pow]
  refine le_trans (mul_le_mul (chosenNearJetBits r s P L b H hmass hL)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hframe (2*r)) (by positivity))
    (by positivity) (by positivity)) ?_
  apply le_trans _ hd
  rw [← Real.rpow_natCast ((2:ℝ)^(_ : ℝ)) (2*r),← Real.rpow_mul h2.le,← Real.rpow_natCast (2:ℝ) (m^4),← Real.rpow_neg h2.le,
      ← Real.rpow_add h2,← Real.rpow_add h2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  linarith

#print axioms chosenNearGrid
end Q484.HeightGrid
