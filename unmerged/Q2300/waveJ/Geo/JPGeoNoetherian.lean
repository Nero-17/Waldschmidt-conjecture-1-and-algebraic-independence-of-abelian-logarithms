import JPGeoClear
import JPGeoSatIdeal
import JMGeoSaturation
namespace Q484.Main
variable {R : Type*} [CommRing R] [IsNoetherianRing R]

theorem JPGeoClear_ideal (π f : R) (J : Ideal R)
    (h : ∀ g ∈ J, ∃ n : ℕ, π ^ n * g ∈ Ideal.span ({f} : Set R)) :
    ∃ n : ℕ, ∀ g ∈ J, π ^ n * g ∈ Ideal.span ({f} : Set R) := by
  obtain ⟨s, hs⟩ := (show Submodule.FG J from IsNoetherian.noetherian J)
  have he : Ideal.span (↑s : Set R) = J := hs
  obtain ⟨n, hn⟩ := JPGeoClear_span π f s (by
    intro g hg
    apply h g
    rw [← he]
    exact Ideal.subset_span (show g ∈ (↑s : Set R) from hg))
  rw [he] at hn
  exact ⟨n, hn⟩

theorem corpet_uniform_sat_bound (π f : R) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Type) [NormedField L] (ev : R →+* L),
      (∀ b, ‖ev b‖ ≤ 1) → ‖ev π‖ = ρ →
      ∀ g ∈ JPGeoSatIdeal π (Ideal.span ({f} : Set R)), ‖ev g‖ ≤ C * ‖ev f‖ := by
  obtain ⟨n, hn⟩ := JPGeoClear_ideal π f (JPGeoSatIdeal π (Ideal.span ({f} : Set R)))
    (fun _ hg => hg)
  refine ⟨(ρ ^ n)⁻¹, inv_pos.mpr (pow_pos hρ n), ?_⟩
  intro L _ ev integral base g hg
  exact corpet_saturated_chart_bound π f n _ hn ρ hρ ev integral base g hg
#print axioms corpet_uniform_sat_bound
end Q484.Main
