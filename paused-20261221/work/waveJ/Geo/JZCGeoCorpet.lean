import JVGeoCorpet

open Filter Topology Q484.Geometry
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false

theorem normalized_uniformizer_root {ρ : ℝ} (hρ : 0 < ρ)
    {d : ℕ} (hd : 0 < d) :
    (ρ ^ d : ℝ) ^ ((d : ℝ)⁻¹) = ρ := by
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, mul_inv_cancel₀ h, Real.rpow_one]

theorem corpet_saturation_tendsto_root
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type*} [CommRing R] {ι : Type} [Fintype ι]
    (φ : ℕ → R →+* valuationSubring p L) (g : ι → R)
    (h : ∀ i, Tendsto (fun n => reductionDistance p L
      (φ n (g i) : L) (φ n (g i)).property) atTop (𝓝 0))
    (π x : R) (hx : x ∈ JPGeoSatIdeal π (Ideal.span (Set.range g)))
    (ρ : ℝ) (hρ : 0 < ρ) (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (raw : ℕ → ℝ) (he : ∀ n, raw n = ρ ^ d n)
    (hnorm : ∀ n, ‖(φ n π : L)‖ = (raw n) ^ ((d n : ℝ)⁻¹)) :
    Tendsto (fun n => reductionDistance p L (φ n x : L)
      (φ n x).property) atTop (𝓝 0) := by
  apply reductionDistance_tendsto_of_eval_saturation p L φ g h π x hx ρ hρ
  apply Eventually.of_forall
  intro n
  rw [hnorm, he, normalized_uniformizer_root hρ (hd n)]

#print axioms corpet_saturation_tendsto_root
end Q484.Main
