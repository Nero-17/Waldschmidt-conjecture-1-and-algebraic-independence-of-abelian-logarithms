import JPGeoNoetherian
open Filter Topology
namespace Q484.Main
variable {R : Type} [CommRing R] [IsNoetherianRing R]
theorem JQGeoSatMaxTendsto (π f : R) (ρ : ℝ) (hρ : 0 < ρ)
    (s : Finset R) (hs : s.Nonempty)
    (hg : ∀ g ∈ s, g ∈ JPGeoSatIdeal π (Ideal.span ({f} : Set R)))
    (L : ℕ → Type) [∀ j, NormedField (L j)]
    (ev : ∀ j, R →+* L j)
    (hb : ∀ᶠ j in atTop, ∀ b, ‖ev j b‖ ≤ 1)
    (hπ : ∀ᶠ j in atTop, ‖ev j π‖ = ρ)
    (hf : Tendsto (fun j => ‖ev j f‖) atTop (𝓝 0)) :
    Tendsto (fun j => s.sup' hs (fun g => ‖ev j g‖)) atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := corpet_uniform_sat_bound π f ρ hρ
  have hu : Tendsto (fun j => C * ‖ev j f‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hf.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · obtain ⟨g, hgs⟩ := hs
    exact Eventually.of_forall fun j =>
      (norm_nonneg (ev j g)).trans (Finset.le_sup' (fun t => ‖ev j t‖) hgs)
  · filter_upwards [hb, hπ] with j hj hk
    apply Finset.sup'_le
    intro g hgs
    exact hbound (L j) (ev j) hj hk g (hg g hgs)
end Q484.Main
