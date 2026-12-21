import Q484.Main.Corpet
namespace Q484.Main
theorem uniformizer_extension_bounds
    {K L : Type*} [NormedField K] [NormedField L]
    (ι : K →+* L) (hι : Isometry ι) (π : K)
    (c : ℝ) (hc : 0 < c) (hle : c ≤ ‖π‖) (n : ℕ) :
    ‖ι π‖ = ‖π‖ ∧ 0 < ‖ι π‖ ∧ c ≤ ‖ι π‖ ∧
    (‖ι π‖ ^ n)⁻¹ = (‖π‖ ^ n)⁻¹ := by
  have hnorm : ‖ι π‖ = ‖π‖ := by
    simpa only [map_zero, dist_zero_right] using hι.dist_eq π 0
  rw [hnorm]
  exact ⟨rfl, hc.trans_le hle, hle, rfl⟩
theorem uniformizer_extension_inv_pow
    {K L : Type*} [NormedField K] [NormedField L]
    (ι : K →+* L) (hι : Isometry ι) (π : K) (n : ℕ) :
    ‖((ι π) ^ n)⁻¹‖ = (‖π‖ ^ n)⁻¹ := by
  have hnorm : ‖ι π‖ = ‖π‖ := by
    simpa only [map_zero, dist_zero_right] using hι.dist_eq π 0
  rw [norm_inv, norm_pow, hnorm]
end Q484.Main
