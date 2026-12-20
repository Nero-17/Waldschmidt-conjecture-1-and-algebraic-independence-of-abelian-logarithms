import Q484.SignedFull.PhysicalEtaCost
namespace Q484.HeightGrid
open Real
set_option maxHeartbeats 1000000

theorem physicalEtaScale {gain rad br dr a j charge : ℝ} {u t : ℕ}
    (hg : 0 < gain) (hr : 2 ≤ rad) (hbr : br ≤ dr)
    (hu : 1 ≤ u) (ha : 0 ≤ a)
    (hcost : charge ≤ gain * rad ^ (br - 1))
    (hspace : 3 * ((t:ℝ) * (u+a)) ≤ 2 * (gain * rad ^ (br - 1)))
    (hframe : j ≤ 2 * (gain * rad ^ (br - 1))) :
    let x := charge/3 + (t:ℝ)*u
    x + a*t ≤ gain * rad ^ (br-1) ∧
    x + t + a*t ≤ gain * rad ^ dr ∧
    j ≤ gain * rad ^ dr ∧
    (t:ℝ) ≤ (2:ℝ)^(t:ℝ) := by
  intro x
  have hr' : 0 < rad := by linarith
  have h₁ : 2 * (gain * rad ^ (br - 1)) ≤ gain * rad ^ dr := by
    calc
      _ ≤ rad * (gain * rad ^ (br - 1)) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = gain * rad ^ br := by
        rw [mul_left_comm, mul_comm rad, ← Real.rpow_add_one hr'.ne', sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hbr) hg.le
  have h₂ : x + a*t ≤ gain * rad ^ (br-1) := by
    unfold x
    linarith only [hcost,hspace]
  have h₃ : (t:ℝ) ≤ (t:ℝ) * (u+a) :=
    le_mul_of_one_le_right (by positivity) ((show (1:ℝ) ≤ u by exact_mod_cast hu).trans (le_add_of_nonneg_right ha))
  refine ⟨h₂,by linarith only [h₁,h₂,h₃,hspace,Nat.cast_nonneg (α:=ℝ) t],hframe.trans h₁,?_⟩
  rw [Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := t)).le

end Q484.HeightGrid
