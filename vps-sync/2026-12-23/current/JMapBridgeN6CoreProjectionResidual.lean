import JMapBridgeN6OrthogonalGapLift

namespace Q484.PackSeven
open Q484.Projection
open scoped InnerProductSpace

/- N6Kodaira, TeX 854–859. Use n6CoreProjectionResidual for the
direct correction on the smooth core before factoring through n6CoreForm.
Supply the actual D, ιH and ιU, the finite closed sections w and their
images vectors, and prove spectral on their orthogonal complement.
The bounded extension and identification of the projected section with
its geometric representative remain downstream. -/
theorem n6CoreProjectionResidual {I E H U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H) (ιU : E →ₗᵢ[ℝ] U)
    (C : ℝ) {m : ℕ} (vectors : Fin m → U) (w : Fin m → E)
    (repr : ∀ i, vectors i = ιU (w i)) (closed : ∀ j i, D j (w i) = 0)
    (spectral : ∀ u : E, (∀ i, ⟪vectors i, ιU u⟫_ℝ = 0) →
      ‖ιU u‖ ≤ C * ‖n6CoreForm ιH (fun j => D j u)‖) :
    ∃ r : E →ₗ[ℝ] U, ∀ u : E,
      ‖r u‖ ≤ C * ‖n6CoreForm ιH (fun j => D j u)‖ ∧
      ιU u - r u ∈ Submodule.span ℝ (Set.range vectors) ∧
      ⟪ιU u - r u, r u⟫_ℝ = 0 ∧
      ∀ y ∈ Submodule.span ℝ (Set.range vectors), ⟪y, r u⟫_ℝ = 0 := by
  classical
  let L := Submodule.span ℝ (Set.range vectors)
  letI : FiniteDimensional ℝ L := Module.Finite.span_of_finite ℝ (Set.finite_range vectors)
  let r : E →ₗ[ℝ] U :=
    ιU.toLinearMap - L.starProjection.toLinearMap.comp ιU.toLinearMap
  refine ⟨r,?_⟩
  intro u
  have rem : r u = ιU u - L.starProjection (ιU u) := rfl
  have ortho : ∀ y ∈ L, ⟪y, r u⟫_ℝ = 0 := by
    rw [rem]
    exact (Submodule.mem_orthogonal L _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := L) (ιU u))
  have proj : ιU u - r u ∈ Submodule.span ℝ (Set.range vectors) := by
    rw [rem,sub_sub_cancel]
    exact L.starProjection_apply_mem (ιU u)
  refine ⟨?_,proj,ortho _ proj,ortho⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp proj
  let z : E := ∑ i, c i • w i
  have hz : ιU z = ιU u - r u := by
    simp only [z,map_sum,map_smul,← repr]
    exact hc
  have lift : ιU (u - z) = r u := by
    rw [map_sub,hz,sub_sub_cancel]
  have eq : (fun j => D j (u - z)) = (fun j => D j u) := by
    funext j
    simp [z,map_sum,map_smul,closed]
  have gap := spectral (u - z) (fun i => by
    rw [lift]
    exact ortho (vectors i) (Submodule.subset_span (Set.mem_range_self i)))
  rw [lift,eq] at gap
  exact gap

#print axioms n6CoreProjectionResidual
end Q484.PackSeven
