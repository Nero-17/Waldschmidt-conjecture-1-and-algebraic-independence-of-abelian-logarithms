import JTGeoCorpet

open Filter Topology Q484.Geometry
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false

theorem eval_mem_span_range {R S : Type*} [CommRing R] [CommRing S]
    {ι : Type*} (φ : R →+* S) (g : ι → R) {x : R}
    (hx : x ∈ Ideal.span (Set.range g)) :
    φ x ∈ Ideal.span (Set.range (fun i => φ (g i))) := by
  have h : Ideal.span (Set.range g) ≤
      Ideal.comap φ (Ideal.span (Set.range (fun i => φ (g i)))) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change φ (g i) ∈ Ideal.span (Set.range (fun j => φ (g j)))
    exact Ideal.subset_span ⟨i, rfl⟩
  exact h hx

theorem reductionDistance_tendsto_of_eval_mem_span
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type*} [CommRing R] {ι : Type} [Fintype ι]
    (φ : ℕ → R →+* valuationSubring p L) (g : ℕ → ι → R)
    (h : ∀ i, Tendsto (fun n => reductionDistance p L
      (φ n (g n i) : L) (φ n (g n i)).property) atTop (𝓝 0))
    (x : ℕ → R) (hx : ∀ᶠ n in atTop, x n ∈ Ideal.span (Set.range (g n))) :
    Tendsto (fun n => reductionDistance p L (φ n (x n) : L)
      (φ n (x n)).property) atTop (𝓝 0) := by
  apply reductionDistance_tendsto_of_eventually_mem_span p L
    (fun n i => φ n (g n i)) h (fun n => φ n (x n))
  filter_upwards [hx] with n hn
  exact eval_mem_span_range (φ n) (g n) hn

#print axioms reductionDistance_tendsto_of_eval_mem_span
end Q484.Main
