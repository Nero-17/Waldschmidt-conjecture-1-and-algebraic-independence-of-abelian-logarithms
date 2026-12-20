import Q484.HeightGrid.StationGridMultiplier
namespace Q484.HeightGrid.Direct
open NumberField Filter Q484.Readout Q484.Scales Q484.MovingCompare

theorem grid_disc_price {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (k eF : ℕ) (BF cW cA : ℝ) {a b : ℝ} (ha : 0 < a) (hb : cA+2 ≤ b) :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    let rad := smoothR m
    let P₀ := (m:ℝ)*(Δ i:ℝ)^a
    let A := (m:ℝ)*rad^(max cW 0 + 4)
    ∀ {F : Type} [Field F] [NumberField F]
      {τ : F →ₐ[ℚ] ℂ} {s d v : ℕ} {base : Q484.Upper.Entry s d → F} {W : ℝ}
      (grid : GridInput τ base v W),
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF * (m:ℝ)^eF →
      s ≤ u → W ≤ (m:ℝ)*rad^cW →
      ∀ {bb archM : ℝ} {len n : ℕ},
      bb ≤ P₀*rad^cA → archM ≤ P₀*rad^cA →
      ((len:ℝ)+1)*((n:ℝ)+2) ≤ (u:ℝ) →
      0 ≤ A ∧ 3 * (2:ℝ)^discCost (grid.G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≤ (2:ℝ)^A ∧
      A+(bb+archM*((len:ℝ)+1))*((n:ℝ)+2) ≤ P₀*rad^b := by
  filter_upwards [grid_disc_budget scale k eF BF cW,
    (scale.R_D (max cW 0 + 4 - cA) ha).def (show (0:ℝ) < 1 by norm_num),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 4),
    (scale.U_R k 1 zero_lt_one).def (show (0:ℝ) < 1 by norm_num)]
    with i disc small hr hu
  intro m u rad P₀ A F _ _ τ s d v base W grid hfield hsu hwidth bb archM len n hbb harch hlen
  have hr4 : 4 ≤ rad := hr
  have hr1 : 1 ≤ rad := by linarith
  have hr0 : 0 < rad := by linarith
  have hP : 0 ≤ P₀ := by unfold P₀; positivity
  have hcost := disc grid hfield hsu hwidth
  refine ⟨by unfold A; positivity, ?_, ?_⟩
  · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hcost)
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1)
        (by norm_num : (0:ℝ)<3), mul_comm]
  have hu' : (u:ℝ) ≤ rad := by
    simpa only [one_mul, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_pos (smoothR_pos _)] using hu
  have hA : A ≤ P₀*rad^cA := by
    change ‖rad^(max cW 0 + 4 - cA)‖ ≤ 1 * ‖(Δ i:ℝ)^a‖ at small
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ rad^(max cW 0 + 4 - cA) by positivity),
      abs_of_nonneg (show 0 ≤ (Δ i:ℝ)^a by positivity), Real.rpow_sub hr0, div_le_iff₀ (by positivity)] at small
    unfold A P₀
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)
  have hprice : 0 ≤ P₀*rad^cA := by positivity
  have h₁ := mul_le_mul_of_nonneg_right
    (add_le_add (hbb.trans (le_mul_of_one_le_right hprice (by simp : 1 ≤ (len:ℝ)+1)))
      (mul_le_mul_of_nonneg_right harch (by positivity : 0 ≤ (len:ℝ)+1)))
    (by positivity : 0 ≤ (n:ℝ)+2)
  refine (add_le_add hA h₁).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hb) hP))
  rw [Real.rpow_add hr0, Real.rpow_two, ← mul_assoc]
  have h₂ := mul_le_mul_of_nonneg_left (hlen.trans hu') hprice
  have h₃ := mul_le_mul_of_nonneg_left (show 1+2*rad ≤ rad^2 by nlinarith) hprice
  linarith only [h₂,h₃]

#print axioms grid_disc_price
end Q484.HeightGrid.Direct
