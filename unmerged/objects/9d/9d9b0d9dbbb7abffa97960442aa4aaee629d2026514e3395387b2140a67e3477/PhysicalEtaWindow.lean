import Q484.SignedFull.PhysicalPrice

namespace Q484.HeightGrid
open Real
set_option maxHeartbeats 1000000

theorem physicalEtaWindow {count norm t arch jet col frame gain rad br dr precision : ℝ}
    {k : ℕ} (hg : 0 < gain) (hr : 2 ≤ rad)
    (hpaid : count * (norm * (t * arch)) ≤ (2:ℝ)^(gain * rad ^ dr))
    (hnear : jet * (col * frame) ≤ (2:ℝ)^(gain * rad ^ dr))
    (hk : 3 * (gain * rad ^ dr) + 1 ≤ (k:ℝ)^4)
    (hp : 2 * (gain * rad ^ dr) + 1 ≤ precision) :
    let radius := ((2:ℝ)^((k:ℝ)^4))⁻¹
    let η := (2:ℝ)^(-2 * (gain * rad ^ dr))
    0 ≤ η ∧ η ≤ 1 ∧ jet * (col * frame * radius) ≤ η - (2:ℝ)^(-precision) ∧
    count * (norm * (t * η * arch)) ≤ (2:ℝ)^(-(gain * rad ^ dr) + 2 * gain * rad ^ (br - 1)) := by
  intro radius η
  have hr' : 0 < rad := by linarith
  have hu : 0 < gain * rad ^ dr := by positivity
  have hη : 0 ≤ η := by unfold η; positivity
  refine ⟨hη,Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith),?_,?_⟩
  · have h₁ : jet * (col * frame * radius) ≤ (2:ℝ)^(-2 * (gain * rad ^ dr)-1) := by
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hnear (show 0 ≤ radius by unfold radius; positivity)).trans ?_
      unfold radius
      rw [← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hk])
    have h₂ : (2:ℝ)^(-precision) ≤ (2:ℝ)^(-2 * (gain * rad ^ dr)-1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hp])
    apply le_sub_iff_add_le.mpr
    refine (add_le_add h₁ h₂).trans ?_
    unfold η
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one]
    exact le_of_eq (by ring)
  · rw [show count * (norm * (t * η * arch)) = count * (norm * (t * arch)) * η by ring]
    refine (mul_le_mul_of_nonneg_right hpaid hη).trans ?_
    unfold η
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : 0 ≤ 2 * gain * rad ^ (br - 1) := by positivity
    linarith only [h]

end Q484.HeightGrid
