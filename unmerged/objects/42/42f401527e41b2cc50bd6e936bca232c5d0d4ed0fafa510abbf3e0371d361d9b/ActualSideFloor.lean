import Q484.SignedFull.ActualOrbitTolerance
namespace Q484.TraceNext
theorem actualSideFloor {m D R a C z : ℝ}
    (hm : 0 ≤ m) (hD : 2 ≤ D) (hR : 1 ≤ R) (ha : 0 ≤ a) (hC : 0 ≤ C) (hz : C ≤ z) :
    m*D^(2*a)*R^C ≤ m*(⌊D⌋₊:ℝ)^(2*a)*(2*R)^(C+2*a) ∧
    m ≤ m*D^(2*a) ∧
    m*D^(2*a)*R^C ≤ m*D^(2*a)*(2*R)^z := by
  have h₀ : 0 ≤ D := by linarith
  have hr : 0 < R := by linarith
  have hd : D ≤ (⌊D⌋₊:ℝ)*(2*R) := calc
    _ ≤ (⌊D⌋₊:ℝ)*2 := by linarith [Nat.lt_floor_add_one D]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hc : R^C ≤ (2*R)^C := Real.rpow_le_rpow hr.le (by linarith) hC
  refine ⟨?_,?_,?_⟩
  · have h := Real.rpow_le_rpow h₀ hd (show 0 ≤ 2*a by positivity)
    rw [Real.mul_rpow (by positivity : 0 ≤ (⌊D⌋₊:ℝ)) (by positivity)] at h
    rw [Real.rpow_add (by positivity : 0 < 2*R)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h hm) hc (by positivity) (by positivity)).trans_eq (by ring)
  · exact le_mul_of_one_le_right hm (Real.one_le_rpow (by linarith) (by positivity))
  · exact mul_le_mul_of_nonneg_left (hc.trans (Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ 2*R) hz)) (by positivity)

end Q484.TraceNext
