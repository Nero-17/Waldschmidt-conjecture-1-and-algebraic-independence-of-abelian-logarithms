import Q484.SignedFull.ActualTailNodeArch
import Q484.SignedFull.ActualTailNodeScale
namespace Q484.ReceivingFull
set_option maxHeartbeats 3200000
theorem actual_tail_all_prices
    (P R c E : ℝ) (D dim scale L n sample q B count : ℕ)
    (H height recvHeight M a fee : ℝ)
    (hp : 1 ≤ P) (hr : 96 ≤ R) (hD : (D:ℝ) ≤ P*R)
    (hdim : (dim:ℝ) ≤ R) (hc : 0 ≤ c) (he : c+4 ≤ E)
    (hs : (scale:ℝ) ≤ (2:ℝ)^(R^c)) (hl : (L:ℝ) ≤ (2:ℝ)^(R^c))
    (hq : 1 < q) (hM : 0 ≤ M) (hh : 0 ≤ height) (hb : H + sample * height ≤ B * Real.log 2)
    (hsize : max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.factorial : ℝ)^count) ≤ (2:ℝ)^M)
    (hcst : 1 + count * (((sample:ℝ)+1)^count * (((sample:ℝ)+1)^count + 1)) ≤ (2:ℝ)^fee)
    (ha : a ≤ P * R^(E-2)) (hf : fee ≤ P * R^(E-2))
    (hm : M ≤ P * R^(E-2))
    (hn : Real.log n ≤ P * R^(E-2) * Real.log 2)
    (hqp : Real.log q ≤ P * R^(E-2) * Real.log 2) :
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    let price := P * R^(E-1)
    4 ≤ R ∧ 1 ≤ price ∧
    (2:ℝ)^a + count * (((sample:ℝ)+1)^count * ((2:ℝ)^a * ((sample:ℝ)+1)^count + 1)) ≤ (2:ℝ)^price ∧
    (n:ℝ) * (Real.exp H * (q:ℝ)^m / (q:ℝ)^e)^2 ≤ (2:ℝ)^price ∧
    ((D:ℝ)+1)^dim ≤ (2:ℝ)^price ∧
    (((1 + scale*(L+L*L+L*L) : ℕ):ℝ)^D)^dim ≤ (2:ℝ)^price := by
  intro e m price
  have hr₀ : 0 < R := by linarith
  have hp₀ : 0 < P := by linarith
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hP : P ≤ P * R^(E-2) :=
    le_mul_of_one_le_right hp₀.le (Real.one_le_rpow (by linarith) (by linarith))
  have hbig : P * R^(E-2)*96 ≤ price := by
    unfold price
    rw [show E-1 = E-2+1 by ring,Real.rpow_add_one hr₀.ne',← mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  refine ⟨by linarith,by linarith,actual_tail_coefficient_price sample count a fee price hcst ?_,
    actual_tail_lift_price n q B H M P price hq hM hp₀.le ?_ ((le_max_left _ _).trans hsize) ?_,
    actual_tail_node_scale_bound P R c E D dim scale L hp (by linarith) hD hdim hc he hs hl⟩
  · have hu : max 0 a ≤ P*R^(E-2) := max_le (by positivity) ha
    linarith
  · exact (le_add_of_nonneg_right (by positivity)).trans hb
  · linarith [mul_le_mul_of_nonneg_right hm h₂.le, mul_le_mul_of_nonneg_right hP h₂.le,
      mul_le_mul_of_nonneg_right hbig h₂.le, show 0 ≤ P * R^(E-2) * Real.log 2 by positivity]
#print axioms actual_tail_all_prices
end Q484.ReceivingFull
