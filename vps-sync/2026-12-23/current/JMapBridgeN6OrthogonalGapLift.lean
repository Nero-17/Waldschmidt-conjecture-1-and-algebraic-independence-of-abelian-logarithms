import JMapBridgeN6RegularizedJetOperator

open scoped InnerProductSpace
namespace Q484.PackSeven

/- N6Kodaira, TeX 854–868. At n6RegularizedJetOperator use P, proj, gap
below for projMap, proj, gap. The actual closed core sections w, their
representation by vectors (and basisRep for the sections), and the spectral
estimate on their orthogonal complement remain to be supplied. -/
theorem n6OrthogonalGapLift {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (ιU : E →ₗᵢ[ℝ] U)
    (C : ℝ) {m : ℕ} (vectors : Fin m → U) (w : Fin m → E)
    (repr : ∀ i, vectors i = ιU (w i)) (closed : ∀ j i, D j (w i) = 0)
    (spectral : ∀ u : E, (∀ i, ⟪vectors i, ιU u⟫_ℝ = 0) →
      ‖ιU u‖ ≤ C * ‖Q484.Projection.n6CoreForm ιH (fun j => D j u)‖) :
    ∃ P : U →L[ℝ] U,
      (∀ u : E, P (ιU u) ∈ Submodule.span ℝ (Set.range vectors)) ∧
      (∀ u : E, ‖ιU u - P (ιU u)‖ ≤ C * ‖Q484.Projection.n6CoreForm ιH (fun j => D j u)‖) := by
  classical
  let L := Submodule.span ℝ (Set.range vectors)
  letI : FiniteDimensional ℝ L := Module.Finite.span_of_finite ℝ (Set.finite_range vectors)
  let P := L.starProjection
  have proj (u : E) : P (ιU u) ∈ Submodule.span ℝ (Set.range vectors) :=
    L.starProjection_apply_mem (ιU u)
  refine ⟨P, proj, ?_⟩
  intro u
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (proj u)
  let z : E := ∑ i, c i • w i
  have hz : ιU z = P (ιU u) := by
    simp only [z, map_sum, map_smul, ← repr]
    exact hc
  have dz (j : I) : D j z = 0 := by
    simp [z, map_sum, map_smul, closed]
  have diff : ιU (u - z) = ιU u - P (ιU u) := by rw [map_sub, hz]
  have orth (i : Fin m) : ⟪vectors i, ιU (u - z)⟫_ℝ = 0 := by
    rw [diff]
    have hm : vectors i ∈ L := Submodule.subset_span (Set.mem_range_self i)
    exact (Submodule.mem_orthogonal L _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := L) (ιU u)) (vectors i) hm
  have gap := spectral (u - z) orth
  have same : (fun j => D j (u - z)) = (fun j => D j u) := by
    funext j
    rw [map_sub, dz, sub_zero]
  rw [diff, same] at gap
  exact gap

#print axioms n6OrthogonalGapLift
end Q484.PackSeven
