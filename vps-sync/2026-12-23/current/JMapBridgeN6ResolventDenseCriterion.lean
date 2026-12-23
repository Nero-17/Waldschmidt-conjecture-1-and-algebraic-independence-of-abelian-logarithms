import Mathlib

namespace Q484.PackSeven
open scoped InnerProductSpace

/- N6Kodaira, TeX 854. At the shifted image approximation step use the
   original core embedding and its nonnegative Laplacian for ι and L.
   Discharge denseU by core density, positive by the energy identity and
   regular by weak shifted regularity on this same core. This supplies
   density for the subsequent weak harmonic section argument. -/
theorem n6ResolventDenseCriterion {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (ι : E →ₗᵢ[ℝ] U) (denseU : DenseRange ι) (L : E →ₗ[ℝ] U)
    (positive : ∀ u, 0 ≤ ⟪ι u, L u⟫_ℝ)
    (regular : ∀ x : U, (∀ v : E, ⟪x, ι v + L v⟫_ℝ = 0) →
      ∃ u : E, ∀ v : E, ⟪x, ι v⟫_ℝ = ⟪ι u, ι v⟫_ℝ) :
    DenseRange (fun v => ι v + L v) := by
  let shift : E →ₗ[ℝ] U := ι.toLinearMap + L
  let S := LinearMap.range shift
  have full : S.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro x hx
    have weak (v : E) : ⟪x, ι v + L v⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' S x).mp hx (shift v) ⟨v,rfl⟩
    obtain ⟨u,hu⟩ := regular x weak
    have same : x = ι u := by
      have eq : (fun y : U => ⟪x,y⟫_ℝ) = (fun y : U => ⟪ι u,y⟫_ℝ) :=
        denseU.equalizer (continuous_const.inner continuous_id)
          (continuous_const.inner continuous_id) (funext hu)
      exact ext_inner_right ℝ (fun y => congrFun eq y)
    have energy := weak u
    rw [same, inner_add_right, real_inner_self_eq_norm_sq] at energy
    rw [same, ← norm_eq_zero]
    nlinarith only [energy, positive u, sq_nonneg ‖ι u‖]
  intro x
  change x ∈ S.topologicalClosure
  rw [full]
  exact Submodule.mem_top

#print axioms n6ResolventDenseCriterion
end Q484.PackSeven
