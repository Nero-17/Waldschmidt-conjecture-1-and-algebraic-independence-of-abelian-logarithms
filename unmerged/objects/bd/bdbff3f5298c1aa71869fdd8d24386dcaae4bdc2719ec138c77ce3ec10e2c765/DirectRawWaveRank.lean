import Q484.MovingCompare.OrbitFromPhysical
import Q484.MovingCompare.OrbitConditioned
import Q484.SignedFull.DirectRawOrbitWave
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true

theorem raw_wave_rank {H n s N len c D u : ℕ} {x R : ℝ}
    (hr : 1 ≤ R) (hb : (len:ℝ)*(2*(c:ℝ)) ≤ R) (hx : 0 ≤ x)
    (hu : 1 ≤ u) (hd : D ≤ 2^(u/2))
    (hrank : coordinateRank H n N s x ((D:ℝ)/R^10) ≤ D/(2*u^500)) :
    let r := 2*coordinateRank H n N s x ((D:ℝ)/R^10)
    (∀ t : Fin (n*s) × Bool, H * ((8*(1/x)*N+4*(2:ℝ)^(waveBit t)) *
      (N:ℝ)^(n-1)) + (waveIndices x).card * ((D:ℝ)/R^10 +
        len*((D:ℝ)*(2*(c:ℝ))/R^31)) ≤ r) ∧ r ≤ 2^u := by
  intro r
  have hpos : 0 < R := zero_lt_one.trans_le hr
  have hρ : (len:ℝ)*((D:ℝ)*(2*(c:ℝ))/R^31) ≤ D/R^10 := by
    rw [← mul_div_assoc, mul_left_comm]
    refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
    rw [mul_assoc, show R^31 = R^21 * R^10 by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hb.trans (le_self_pow₀ hr (by decide : 21 ≠ (0:ℕ)))) (by positivity)) (by positivity)
  constructor
  · intro t
    have h := (coordinateRank_le.mp (le_refl (coordinateRank H n N s x ((D:ℝ)/R^10)))) t
    unfold r
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have h₀ : 0 ≤ (H:ℝ) * ((8*(1/x)*N+4*(2:ℝ)^(waveBit t)) * (N:ℝ)^(n-1)) := by positivity
    linarith only [h,h₀,mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg (waveIndices x).card : (0:ℝ) ≤ _)]
  · have h := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*u^500)).mp hrank
    unfold r
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right 2 (pow_pos hu _))).trans
      (h.trans (hd.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self u 2))))

#print axioms raw_wave_rank
end Q484.MovingCompare
