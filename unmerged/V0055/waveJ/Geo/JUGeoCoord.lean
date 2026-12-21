import JSGeoGraphJoin
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Main
theorem graph_ring_translate {I K L σ ι R : Type} [Fintype I] [Field K] [NormedField L] [IsUltrametricDist L] [CommRing R]
    (s : Finset ι) (P : I → ι → MvPolynomial σ L) (i : I) {c : ℝ} (hc : 0 < c)
    (X Z : I → R) (A B : ι → R) (C : I → ι → R)
    (graph : ∀ j, X i * Z j - X j * Z i = ∑ k ∈ s, C j k * (A k - B k)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ : R →+* L) (u : σ → L) (y w : Spec (.of L) ⟶ space I K),
      Normalized y (fun j => φ (X j)) → Normalized w (fun j => φ (Z j)) →
      c ≤ ‖φ (X i)‖ → (∀ l, ‖u l‖ ≤ 1) → (∀ k ∈ s, ‖φ (A k) - φ (B k)‖ ≤ δ) →
      (∀ j, ∀ k ∈ s, φ (C j k) = MvPolynomial.eval u (P j k)) →
      inChart w i ∧ ∀ z' : I → L, Normalized w z' → c ≤ ‖z' i‖ := by
  obtain ⟨δ, positive, transfer⟩ := graph_polynomial_translate (K := K) s P i hc
  refine ⟨δ, positive, ?_⟩
  intro φ u y w hy hw hi hu close coeff
  refine transfer y w (fun j => φ (X j)) (fun j => φ (Z j)) u (fun k => φ (A k)) (fun k => φ (B k)) hy hw hi hu close ?_
  intro j
  have h := congrArg φ (graph j)
  simp only [map_sub, map_mul, map_sum] at h
  refine h.trans (Finset.sum_congr rfl ?_)
  intro k hk
  rw [coeff j k hk]
end Q484.Main
