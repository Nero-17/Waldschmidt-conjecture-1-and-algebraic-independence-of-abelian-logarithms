import JActualHeightPowerSamples
namespace Q484.Height
open Filter Topology
set_option maxHeartbeats 3200000

theorem actualGammaSamples {p : ℕ} [Fact p.Prime]
    {I : Type} [Finite I] [LinearOrder I] (n₀ : ℕ)
    (x : ℚ_[p]) (v l : I → Fin 2 → ℚ_[p]) (χ : I → ℚ_[p])
    (Z g : I → I → ℚ_[p]) (S : Matrix (Fin 2) (Fin 2) ℚ_[p])
    (r : ℝ) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop,
      let a := (p : ℚ_[p]) ^ m
      ‖a * x‖ < r ∧
      (∀ i b, ‖a * v i b - n₀ * (a * x) * l i b‖ < r) ∧
      (∀ i j, i ≤ j → ‖a * Z i j - χ j * (a * v i 0) +
        l j 0 * (a * v i 1) - n₀ * (a * x) * g i j‖ < r) ∧
      (∀ i j, ‖a * S i j‖ < r) := by
  have ha : Tendsto (fun m : ℕ => (p : ℚ_[p]) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  have small (c : ℚ_[p]) : ∀ᶠ m : ℕ in atTop, ‖(p : ℚ_[p]) ^ m * c‖ < r := by
    have hc : Tendsto (fun m : ℕ => (p : ℚ_[p]) ^ m * c) atTop (𝓝 0) := by
      simpa using ha.mul_const c
    exact hc.norm.eventually (gt_mem_nhds (by simpa using hr))
  have hv : ∀ᶠ m : ℕ in atTop, ∀ i b,
      ‖(p : ℚ_[p]) ^ m * (v i b - n₀ * x * l i b)‖ < r :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun b => small _
  have hZ : ∀ᶠ m : ℕ in atTop, ∀ i j,
      ‖(p : ℚ_[p]) ^ m *
        (Z i j - χ j * v i 0 + l j 0 * v i 1 - n₀ * x * g i j)‖ < r :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => small _
  have hS : ∀ᶠ m : ℕ in atTop, ∀ i j, ‖(p : ℚ_[p]) ^ m * S i j‖ < r :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => small _
  filter_upwards [small x, hv, hZ, hS] with m hx hm hn hs
  refine ⟨hx, ?_, ?_, hs⟩
  · intro i b
    rw [show (p : ℚ_[p])^m * v i b - n₀ * ((p : ℚ_[p])^m * x) * l i b =
      (p : ℚ_[p])^m * (v i b - n₀ * x * l i b) by ring]
    exact hm i b
  · intro i j _
    rw [show (p : ℚ_[p])^m * Z i j - χ j * ((p : ℚ_[p])^m * v i 0) +
        l j 0 * ((p : ℚ_[p])^m * v i 1) - n₀ * ((p : ℚ_[p])^m * x) * g i j =
        (p : ℚ_[p])^m * (Z i j - χ j * v i 0 + l j 0 * v i 1 - n₀ * x * g i j) by ring]
    exact hn i j
end Q484.Height
