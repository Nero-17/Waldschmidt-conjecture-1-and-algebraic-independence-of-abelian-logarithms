import JMapBridgeN6FiniteZeroModes

namespace Q484.PackSeven
open scoped InnerProductSpace

/- N6Kodaira at the weighted spectral gap step. Take wCore and dense
from the same n6FiniteZeroModes call, with the geometric core D, its
formal adjoints A and the original isometry ιU. Discharge adj by the
core integration by parts identity and hu by orthogonality to the
chosen finite modes. Use the result for the gap on all closed sections. -/
theorem n6ZeroModeOrthogonalTransfer {I E U : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D A : I → E →ₗ[ℝ] E) (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    {count : ℕ} (wCore : Fin count → E) :
    let L := Submodule.span ℝ (Set.range fun i => ιU (wCore i))
    let V := Submodule.span ℝ (Set.range fun p : I × E => ιU (A p.1 p.2))
    ((Lᗮ : Set U) ⊆ closure (V : Set U)) →
    ∀ u : E, (∀ i, ⟪ιU (wCore i),ιU u⟫_ℝ = 0) →
      ∀ z : E, (∀ j, D j z = 0) → ⟪ιU z,ιU u⟫_ℝ = 0 := by
  intro L V dense u hu z hz
  have spanU : L ≤ (Submodule.span ℝ {ιU u})ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hu i)
  have perp : ιU u ∈ Lᗮ := by
    apply (L.mem_orthogonal _).mpr
    intro w hw
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (spanU hw)
  have spanZ : V ≤ (Submodule.span ℝ {ιU z})ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,v⟩,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪ιU z,ιU (A j v)⟫_ℝ = 0
    rw [ιU.inner_map_map, ← adj, hz, inner_zero_left]
  have closed : IsClosed ((Submodule.span ℝ {ιU z})ᗮ : Set U) :=
    (Submodule.span ℝ {ιU z}).isClosed_orthogonal
  have limit : ιU u ∈ (Submodule.span ℝ {ιU z})ᗮ :=
    closure_minimal (show (V : Set U) ⊆ ((Submodule.span ℝ {ιU z})ᗮ : Set U) from spanZ)
      closed (dense perp)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp limit

#print axioms n6ZeroModeOrthogonalTransfer
end Q484.PackSeven
