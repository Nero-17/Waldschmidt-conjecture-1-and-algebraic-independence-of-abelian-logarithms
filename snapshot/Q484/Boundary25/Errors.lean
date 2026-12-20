import Q484.Spectral.SJTestN7

namespace Q484.Spectral
open Real Filter Topology Q484.Tensor
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

variable {r R : ℕ} {J : Type} [Fintype J] (P : ∀ R, J → FixedPorts r R)
    {S : Type} [Fintype S] (snap : ↥(latticeLocations (P R)) → S)

theorem sjErrorsOnPorts
    (Y V : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet (P R)) s) → ℂ)
    {N h : ℕ} {rate : ℝ}
    (approx : ∃ B E : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet (P R)) s) → ℂ,
      (∀ z, Y z = V z + B z + E z) ∧
      (∀ z, ∃ p : ℤ, B z = (2 : ℂ)^⌈rate * N⌉₊ * (p : ℂ)) ∧
      (∀ z, ‖E z‖ ≤ (2 : ℝ)^(-(rate*N))) ∧
      (∀ z, ∃ a : ℤ, (2 : ℂ)^h * E z = (a : ℂ))) :
    ∃ B E : (∀ u : N6Port P R, ZMod (P R u.1).m) → ℂ,
      (∀ w, Y ((n6PortWords P snap).symm w) =
        V ((n6PortWords P snap).symm w) + B w + E w) ∧
      (∀ w, ∃ p : ℤ, B w = (2 : ℂ)^⌈rate * N⌉₊ * (p : ℂ)) ∧
      (∀ w, ‖E w‖ ≤ (2 : ℝ)^(-(rate*N))) ∧
      (∀ w, ∃ a : ℤ, (2 : ℂ)^h * E w = (a : ℂ)) := by
  obtain ⟨B, E, eq, div, small, integral⟩ := approx
  exact ⟨fun w => B ((n6PortWords P snap).symm w),
    fun w => E ((n6PortWords P snap).symm w),
    fun w => eq _, fun w => div _, fun w => small _, fun w => integral _⟩

theorem sjErrorsFixedExponent {N : ℕ → ℕ} {rate : ℕ → ℝ}
    (rates : Tendsto rate atTop atTop) (c : ℝ) :
    ∀ᶠ k in atTop, ∀ z : ℂ, ‖z‖ ≤ (2 : ℝ)^(-(rate k * N k)) →
      ‖z‖ ≤ (2 : ℝ)^(-(c * N k)) := by
  filter_upwards [rates.eventually (eventually_ge_atTop c)] with k hk
  intro z hz
  exact hz.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (neg_le_neg (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))))

end
end Q484.Spectral
