import Q484.SignedFull.PhysicalEtaWindow

namespace Q484.HeightGrid
open Real
set_option maxHeartbeats 1500000

theorem physicalEtaCost {good bad norm arch jet col frame gain rad br dr precision : ℝ}
    {k t : ℕ} {x a j b : ℝ} (hg : 0 < gain) (hr : 2 ≤ rad)
    (hgood : 0 ≤ good * norm) (hbad : 0 ≤ bad * norm) (harch : 0 ≤ arch)
    (hgood' : good * norm ≤ (2:ℝ)^x) (hbad' : bad * norm ≤ (2:ℝ)^x)
    (ha : arch + 1 ≤ (2:ℝ)^a) (ht : (t:ℝ) ≤ (2:ℝ)^b)
    (hj : jet * (col * frame) ≤ (2:ℝ)^j)
    (hbase : x + a*t ≤ gain * rad ^ (br-1))
    (hpair : x + b + a*t ≤ gain * rad ^ dr)
    (hframe : j ≤ gain * rad ^ dr)
    (hk : 3 * (gain * rad ^ dr) + 1 ≤ (k:ℝ)^4)
    (hp : 2 * (gain * rad ^ dr) + 1 ≤ precision) :
    let radius := ((2:ℝ)^(k^4))⁻¹
    let η := (2:ℝ)^(-2 * (gain * rad ^ dr))
    0 ≤ η ∧ η ≤ 1 ∧ jet * (col * frame * radius) ≤ η - (2:ℝ)^(-precision) ∧
    bad * (norm * arch^t) ≤ (2:ℝ)^(gain * rad ^ (br-1)) ∧
    good * (norm * (t * η * (arch+1)^t)) ≤ (2:ℝ)^(-(gain * rad ^ dr) + 2 * gain * rad ^ (br - 1)) := by
  intro radius η
  have h₂ : (0:ℝ) < 2 := by norm_num
  have ht' : (arch+1)^t ≤ (2:ℝ)^(a*(t:ℝ)) := by
    rw [Real.rpow_mul_natCast h₂.le]
    exact pow_le_pow_left₀ (by positivity) ha _
  have paid : good * (norm * (t * (arch+1)^t)) ≤ (2:ℝ)^(gain * rad ^ dr) := by
    rw [← mul_assoc, ← mul_assoc]
    refine (mul_le_mul (mul_le_mul hgood' ht (by positivity) (by positivity)) ht'
      (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add h₂, ← Real.rpow_add h₂]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hpair
  have near := hj.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hframe)
  obtain ⟨hη,hη',hn,hp'⟩ := physicalEtaWindow (br := br) hg hr paid near hk hp
  refine ⟨hη,hη',?_,?_,hp'⟩
  · unfold radius
    rw [← Real.rpow_natCast, Nat.cast_pow]
    exact hn
  · rw [← mul_assoc]
    refine (mul_le_mul hbad' ((pow_le_pow_left₀ harch (by linarith : arch ≤ arch+1) t).trans ht')
      (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add h₂]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hbase

end Q484.HeightGrid
