import Q484.Corpet25.Model

namespace Q484.Main

/-- Q484, lines 891–895. On a maximal-coordinate chart a fixed power
of the uniformizer clears the saturation. This estimate works uniformly
for all integral evaluations and all generators of the saturated ideal. -/
theorem corpet_saturated_chart_bound
    {R L : Type*} [CommRing R] [NormedField L]
    (π f : R) (n : ℕ) (J : Ideal R)
    (clears : ∀ g ∈ J, π ^ n * g ∈ Ideal.span ({f} : Set R))
    (ρ : ℝ) (hρ : 0 < ρ)
    (ev : R →+* L) (integral : ∀ b, ‖ev b‖ ≤ 1) (base : ‖ev π‖ = ρ)
    (g : R) (hg : g ∈ J) :
    ‖ev g‖ ≤ (ρ ^ n)⁻¹ * ‖ev f‖ := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (clears g hg)
  have h := congrArg ev hb
  rw [map_mul, map_pow, map_mul] at h
  apply (le_inv_mul_iff₀ (pow_pos hρ n)).mpr
  calc
    ρ ^ n * ‖ev g‖ = ‖ev π ^ n * ev g‖ := by rw [norm_mul, norm_pow, base]
    _ = ‖ev f‖ * ‖ev b‖ := by rw [h, norm_mul]
    _ ≤ ‖ev f‖ := mul_le_of_le_one_right (norm_nonneg _) (integral b)

/-- The nonempty finite collection can depend on the chosen chart.
The same factor controls the maximum, independently of the evaluation. -/
theorem corpet_saturated_chart_max
    {R L : Type*} [CommRing R] [NormedField L]
    (π f : R) (n : ℕ) (J : Ideal R)
    (clears : ∀ g ∈ J, π ^ n * g ∈ Ideal.span ({f} : Set R))
    (ρ : ℝ) (hρ : 0 < ρ)
    (ev : R →+* L) (integral : ∀ b, ‖ev b‖ ≤ 1) (base : ‖ev π‖ = ρ)
    (s : Finset R) (hs : s.Nonempty) (mem : ∀ g ∈ s, g ∈ J) :
    0 ≤ s.sup' hs (fun g => ‖ev g‖) ∧
      s.sup' hs (fun g => ‖ev g‖) ≤ (ρ ^ n)⁻¹ * ‖ev f‖ := by
  constructor
  · obtain ⟨g, hg⟩ := hs
    exact (norm_nonneg (ev g)).trans (Finset.le_sup' (fun b => ‖ev b‖) hg)
  · apply Finset.sup'_le
    intro g hg
    exact corpet_saturated_chart_bound π f n J clears ρ hρ ev integral base g (mem g hg)

#print axioms corpet_saturated_chart_max
end Q484.Main
