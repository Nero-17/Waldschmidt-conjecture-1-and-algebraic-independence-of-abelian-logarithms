import JUGeoCorpet
import JPGeoSatIdeal

open Filter Topology Q484.Geometry
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false

theorem reductionDistance_tendsto_of_eval_saturation
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type*} [CommRing R] {ι : Type} [Fintype ι]
    (φ : ℕ → R →+* valuationSubring p L) (g : ι → R)
    (h : ∀ i, Tendsto (fun n => reductionDistance p L
      (φ n (g i) : L) (φ n (g i)).property) atTop (𝓝 0))
    (π x : R) (hx : x ∈ JPGeoSatIdeal π (Ideal.span (Set.range g)))
    (ρ : ℝ) (hρ : 0 < ρ) (hπ : ∀ᶠ n in atTop, ‖(φ n π : L)‖ = ρ) :
    Tendsto (fun n => reductionDistance p L (φ n x : L)
      (φ n x).property) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := hx
  have ht := reductionDistance_tendsto_of_eval_mem_span p L φ (fun _ => g) h
    (fun _ => π ^ k * x) (Eventually.of_forall fun _ => hk)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos (pow_pos hρ k) hε)), hπ]
    with n hn hnπ
  change reductionDistance p L (φ n (π ^ k * x) : L)
    (φ n (π ^ k * x)).property < ρ ^ k * ε at hn
  rw [reductionDistance_eq] at hn
  rw [map_mul, map_pow] at hn
  change ‖(φ n π : L) ^ k * (φ n x : L)‖ < ρ ^ k * ε at hn
  rw [norm_mul, norm_pow, hnπ] at hn
  rw [reductionDistance_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact (mul_lt_mul_iff_right₀ (pow_pos hρ k)).mp hn

#print axioms reductionDistance_tendsto_of_eval_saturation
end Q484.Main
