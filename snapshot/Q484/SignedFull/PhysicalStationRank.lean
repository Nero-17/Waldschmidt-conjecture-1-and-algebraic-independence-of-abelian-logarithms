import Q484.TraceNext.RankUniform
import Q484.TraceNext.DimensionCast

namespace Q484.TraceNext
open Q484.Scales Filter Asymptotics

theorem physicalStationRank {M D : ℕ → ℕ} (h : PaperScale M D) (k : ℕ)
    (initial : ℕ → ℝ)
    (hi : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (M i):ℝ)^(-c))) :
    ∀ᶠ i in atTop,
    let R := smoothR (M i)
    let u := auxU k (M i)
    ∀ {H ca ci b N ρ : ℕ},
      0 < H → 0 < ca → 0 < ci → N^b ≤ ca*ci →
      ρ ≤ ⌊((H*N^b:ℕ):ℝ)/stationWeight R (initial i)⌋₊ →
      (ρ:ℝ)/((ca:ℝ)*ci*H) ≤ ((u:ℝ)^500)⁻¹ := by
  have small := (dimensionCast (U := fun i => auxU k (M i))
    (δ := fun i => (stationWeight (smoothR (M i)) (initial i))⁻¹)
    (fun c _ => stationWeight_negligible h k initial hi c)).2
  filter_upwards [small.bound one_pos] with i hs
  intro R u H ca ci b N ρ hH hca hci hcover hρ
  have hW : 0 < stationWeight R (initial i) := (stationWeight_bounds (smoothR_pos _)).1
  have he : (stationWeight R (initial i))⁻¹ ≤ ((u:ℝ)^500)⁻¹ := by
    simp only [Real.norm_eq_abs, one_mul,abs_inv,abs_pow,Nat.abs_cast] at hs
    exact (le_abs_self _).trans (by simpa only [abs_inv] using hs)
  have hc : ((H*N^b:ℕ):ℝ) ≤ (ca:ℝ)*ci*H := by
    rw [mul_comm H]
    exact_mod_cast Nat.mul_le_mul_right H hcover
  apply (div_le_iff₀ (by positivity : 0 < (ca:ℝ)*ci*H)).mpr
  refine (Nat.cast_le.mpr hρ).trans ((Nat.floor_le (by positivity)).trans ?_)
  rw [div_eq_mul_inv,mul_comm (((u:ℝ)^500)⁻¹)]
  exact mul_le_mul hc he (by positivity) (by positivity)

end Q484.TraceNext
