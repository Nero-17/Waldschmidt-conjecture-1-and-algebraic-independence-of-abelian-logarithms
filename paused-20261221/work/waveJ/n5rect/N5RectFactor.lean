import Mathlib.LinearAlgebra.Quotient.Basic

namespace Q484

variable {R V W ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The same quotient map is the right factor for every symbol. -/
theorem n5Rect_common_right_factor (f : ι → V →ₗ[R] W)
    (K : Submodule R V) (h : ∀ i, K ≤ LinearMap.ker (f i)) :
    ∃ g : ι → (V ⧸ K) →ₗ[R] W, ∀ i, (g i).comp K.mkQ = f i := by
  refine ⟨fun i => K.liftQ (f i) (h i), ?_⟩
  intro i
  apply LinearMap.ext
  intro x
  rfl

theorem n5Rect_factor_intersection (f : ι → V →ₗ[R] W) :
    ∃ g : ι → (V ⧸ (⨅ i, LinearMap.ker (f i))) →ₗ[R] W,
      ∀ i, (g i).comp (⨅ j, LinearMap.ker (f j)).mkQ = f i := by
  exact n5Rect_common_right_factor f _ (fun i => iInf_le _ i)

end Q484
