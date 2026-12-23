import JV10RowsA1712
import JStage1631JetBudget

namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical
set_option maxHeartbeats 1600000

theorem boxTensorRowsBudget001 {K E T F ι κ : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype F]
    [AddCommGroup T] [Module K T]
    (box : Submodule K E) (d J L k m R : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (F × ↥(jetIndices d J) → K)))
    (rowsA : ι → F × ↥(jetIndices d J)) (rowsB : κ → F × ↥(jetIndices d J))
    (hcover : ∀ z, z ∉ Set.range rowsA → z ∉ Set.range rowsB →
      z.2.val ∉ jetIndices d (J-L^k*m)) :
    let tensor := (differential direction).comp box.subtype
    ∃ g : ι ⊕ κ → (box ⧸ LinearMap.ker tensor) →ₗ[K] K,
      (∀ x : box, ∀ z, g z ((LinearMap.ker tensor).mkQ x) =
        differential direction x.val (Sum.elim rowsA rowsB z)) ∧
      ∀ s : Set box, (∀ x ∈ s, ∀ z, g z ((LinearMap.ker tensor).mkQ x) = 0) →
      R^18 * (finrank K (LinearMap.range tensor) + finrank K (Submodule.span K s)) ≤
        R^18 * finrank K box + Fintype.card F * (jetIndices d J).card := by
  intro tensor
  obtain ⟨g,_,hB,hA⟩ := boxTensorRows1712 box d J direction differential rowsA rowsB
  have evalRow : ∀ x : box, ∀ z, g z ((LinearMap.ker tensor).mkQ x) =
      differential direction x.val (Sum.elim rowsA rowsB z) := by
    intro x z
    cases z with
    | inl i => exact hA x i
    | inr j => exact DFunLike.congr_fun (hB j) x
  refine ⟨g,evalRow,?_⟩
  intro s hz
  apply stationJetTerminalBudget d J L k m R hd hJ hbudget tensor rowsA rowsB hcover s
  · intro x hx i
    exact (evalRow x (.inl i)).symm.trans (hz x hx (.inl i))
  · intro x hx j
    exact (evalRow x (.inr j)).symm.trans (hz x hx (.inr j))
end Q484.Tensor
