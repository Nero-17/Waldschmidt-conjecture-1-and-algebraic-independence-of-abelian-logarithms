import N5RectFactor
import JStage1631JetBudget

namespace Q484.Tensor
open Module Q484.Smooth

theorem boxTensorRows1712 {K E T F ι κ : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup T] [Module K T]
    (box : Submodule K E) (d J : ℕ) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (F × ↥(jetIndices d J) → K)))
    (rowsA : ι → F × ↥(jetIndices d J)) (rowsB : κ → F × ↥(jetIndices d J)) :
    let tensor := (differential direction).comp box.subtype
    ∃ g : ι ⊕ κ → (box ⧸ LinearMap.ker tensor) →ₗ[K] K,
      (∀ i, (g (.inl i)).comp (LinearMap.ker tensor).mkQ =
        (LinearMap.proj (rowsA i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor) ∧
      (∀ j, (g (.inr j)).comp (LinearMap.ker tensor).mkQ =
        (LinearMap.proj (rowsB j) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor) ∧
      ∀ (x : box) i, g (.inl i) ((LinearMap.ker tensor).mkQ x) =
        differential direction x.val (rowsA i) := by
  intro tensor
  let station := fun z : ι ⊕ κ =>
    (LinearMap.proj (Sum.elim rowsA rowsB z) :
      (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
  have hk : ∀ z, LinearMap.ker tensor ≤ LinearMap.ker (station z) := by
    intro z x hx
    change tensor x (Sum.elim rowsA rowsB z) = 0
    rw [LinearMap.mem_ker.mp hx]
    rfl
  obtain ⟨g,hg⟩ := Q484.n5Rect_common_right_factor station (LinearMap.ker tensor) hk
  refine ⟨g,fun i => hg (.inl i),fun j => hg (.inr j),?_⟩
  intro x i
  exact DFunLike.congr_fun (hg (.inl i)) x
end Q484.Tensor
