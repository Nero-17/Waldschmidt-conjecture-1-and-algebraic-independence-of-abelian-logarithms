import JSGeoGraph
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Main
theorem graph_polynomial_translate
    {I K L σ ι : Type} [Fintype I] [Field K] [NormedField L] [IsUltrametricDist L]
    (s : Finset ι) (P : I → ι → MvPolynomial σ L)
    (i : I) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (y w : Spec (.of L) ⟶ space I K) (x z : I → L)
        (u : σ → L) (a b : ι → L),
      Normalized y x → Normalized w z → c ≤ ‖x i‖ →
      (∀ k, ‖u k‖ ≤ 1) → (∀ k ∈ s, ‖a k - b k‖ ≤ δ) →
      (∀ j, x i * z j - x j * z i =
        ∑ k ∈ s, MvPolynomial.eval u (P j k) * (a k - b k)) →
      inChart w i ∧ ∀ z' : I → L, Normalized w z' → c ≤ ‖z' i‖ := by
  classical
  choose radius positive small using fun j => graph_cross_difference_uniform s (P j) hc
  obtain ⟨j, _, least⟩ := Finset.exists_min_image Finset.univ radius ⟨i, Finset.mem_univ i⟩
  refine ⟨radius j, positive j, ?_⟩
  intro y w x z u a b hy hw hi hu hab graph
  apply corpet_cross_chart_lower hy hw i hc hi
  intro k
  rw [graph k]
  exact small k u a b hu (fun t ht => (hab t ht).trans (least k (Finset.mem_univ _)))
#print axioms graph_polynomial_translate
end Q484.Main
