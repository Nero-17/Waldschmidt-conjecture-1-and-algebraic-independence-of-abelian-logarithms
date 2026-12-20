import Q484.SignedFull.EndpointWideFinite

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk

/-- The right coordinates are fixed before the layer and the embedding vary. -/
theorem endpointWideChi {I J : Type} [Fintype I] {K : Type}
    [NormedField K] [IsUltrametricDist K] (t s : I → K)
    {L : Type} [NormedField L] (τ : K →+* L) (hτ : ∀ a, ‖τ a‖ = ‖a‖)
    (z : MarkParam I J → L) (h : ∀ i, z (.inr i) = τ (t i + (s i)⁻¹)) :
    ∀ i, ‖z (.inr i)‖ ≤ ∑ j, max ‖t j‖ ‖s j‖⁻¹ := by
  classical
  intro i
  rw [h, hτ]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  rw [norm_inv]
  exact Finset.single_le_sum (f := fun j => max ‖t j‖ ‖s j‖⁻¹)
    (fun j _ => (norm_nonneg _).trans (le_max_left _ _)) (Finset.mem_univ i)

/-- At the torus endpoint the root and exponential are units in norm. -/
theorem endpointWideTorus {J F K : Type} [Field F] [NormedField K]
    (σ : F →+* K) (ρ : J → F) (root expTerm V : J → K)
    (tor : ∀ j, root j * expTerm j * V j = σ (ρ j))
    (hr : ∀ j, ‖root j‖ = 1) (he : ∀ j, ‖expTerm j‖ = 1)
    {lower upper : ℝ} (hl : 0 < lower)
    (hV : ∀ j, lower ≤ ‖V j‖ ∧ ‖V j‖ ≤ upper) (j : J) (sign : Bool) :
    ‖σ (if sign then ρ j else (ρ j)⁻¹)‖ ≤ max upper lower⁻¹ := by
  have hρ : ∀ i, lower ≤ ‖σ (ρ i)‖ ∧ ‖σ (ρ i)‖ ≤ upper := by
    intro i
    rw [← tor, norm_mul, norm_mul, hr, he, one_mul, one_mul]
    exact hV i
  simpa only [apply_ite σ, map_inv₀] using
    (endpointWideInverse (fun i => σ (ρ i)) hl hρ j sign)

#print axioms endpointWideChi
#print axioms endpointWideTorus
end Q484.Signed.Direct
