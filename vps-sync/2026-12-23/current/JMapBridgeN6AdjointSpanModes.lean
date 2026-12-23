import JMapBridgeN6RellichCoreGap
import JMapBridgeN6CompactSmoothingOperator

namespace Q484.PackSeven
open Q484.Projection
open scoped InnerProductSpace
set_option maxHeartbeats 1600000

variable {I E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]

theorem n6RemoveSectionModes (ιU : E →ₗᵢ[ℝ] U) (L Aspace : Submodule ℝ U)
    (denseU : DenseRange ιU) (orth : Aspace ≤ Lᗮ)
    (modes : ∀ u, ιU u ∈ closure ((L ⊔ Aspace : Submodule ℝ U) : Set U)) :
    (Lᗮ : Set U) ⊆ closure (Aspace : Set U) := by
  have sub : Set.range ιU ⊆ closure ((L ⊔ Aspace : Submodule ℝ U) : Set U) := by
    rintro _ ⟨u,rfl⟩
    exact modes u
  intro x hx
  have hx' := closure_minimal sub isClosed_closure (denseU x)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,hy,disty⟩ := Metric.mem_closure_iff.mp hx' ε hε
  obtain ⟨l,hl,a,ha,rfl⟩ := Submodule.mem_sup.mp (show y ∈ L ⊔ Aspace from hy)
  have hxa : x - a ∈ Lᗮ := (Lᗮ).sub_mem hx (orth ha)
  have hinner : ⟪x - a,l⟫_ℝ = 0 := (Submodule.mem_orthogonal' L _).mp hxa l hl
  refine ⟨a,ha,lt_of_le_of_lt ?_ disty⟩
  rw [dist_eq_norm,dist_eq_norm,add_comm l a,← sub_sub]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real (x - a) l,hinner,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/- N6Kodaira, TeX 854: in n6CompactSmoothingOperator use the same Dc, Ac,
   ιU, adj, denseU, wCore and closed; replace dense at the n6RellichCoreGap
   call by the second projection below. Supply modes from the actual
   approximation of each core element by sections and adjoint images.
   The finite graph-norm approximations and basisRep remain independent. -/
theorem n6AdjointSpanModes (D A : I → E →ₗ[ℝ] E) (ιU : E →ₗᵢ[ℝ] U)
    (adj : ∀ i (u v : E), ⟪D i u,v⟫_ℝ = ⟪u,A i v⟫_ℝ)
    {m : ℕ} (w : Fin m → E) (closed : ∀ j i, D j (w i) = 0)
    (denseU : DenseRange ιU) :
    let L := Submodule.span ℝ (Set.range fun i => ιU (w i))
    let Aspace := Submodule.span ℝ (Set.range fun p : I × E => ιU (A p.1 p.2))
    (∀ u, ιU u ∈ closure ((L ⊔ Aspace : Submodule ℝ U) : Set U)) →
    Aspace ≤ Lᗮ ∧ (Lᗮ : Set U) ⊆ closure (Aspace : Set U) := by
  intro L Aspace modes
  have orth : Aspace ≤ Lᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,v⟩,rfl⟩
    apply (Submodule.mem_orthogonal L _).mpr
    intro y hy
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (show y ∈ Submodule.span ℝ (Set.range fun i => ιU (w i)) from hy)
    rw [← hc, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    change ⟪c i • ιU (w i),ιU (A j v)⟫_ℝ = 0
    rw [inner_smul_left, ιU.inner_map_map, ← adj j (w i) v, closed, inner_zero_left, mul_zero]
  exact ⟨orth,n6RemoveSectionModes ιU L Aspace denseU orth modes⟩

#print axioms n6RemoveSectionModes
#print axioms n6AdjointSpanModes
end Q484.PackSeven
