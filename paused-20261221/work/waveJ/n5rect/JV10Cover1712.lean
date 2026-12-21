import JStage1631JetBudget
import N5RectStack

namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

theorem terminalSplitKernel1712 {K E F : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Fintype F]
    (d J L k m R : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J)
    (tensor : E →ₗ[K] (F × ↥(jetIndices d J) → K))
    (first : F × ↥(jetIndices d J) → Prop) :
    let rowsA := fun z : {z : F × ↥(jetIndices d J) //
      z.2.val ∈ jetIndices d (J-L^k*m) ∧ first z} => z.val
    let rowsB := fun z : {z : F × ↥(jetIndices d J) //
      z.2.val ∈ jetIndices d (J-L^k*m) ∧ ¬ first z} => z.val
    let A := fun i => (LinearMap.proj (rowsA i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let B := fun i => (LinearMap.proj (rowsB i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let s := LinearMap.ker ((LinearMap.pi A).prod (LinearMap.pi B))
    R^18 * (finrank K (LinearMap.range tensor) + finrank K s) ≤
      R^18 * finrank K E + Fintype.card F * (jetIndices d J).card := by
  intro rowsA rowsB A B s
  have cover : ∀ z, z ∉ Set.range rowsA → z ∉ Set.range rowsB →
      z.2.val ∉ jetIndices d (J-L^k*m) := by
    intro z ha hb hz
    by_cases h : first z
    · exact ha ⟨⟨z,hz,h⟩,rfl⟩
    · exact hb ⟨⟨z,hz,h⟩,rfl⟩
  have h := stationJetTerminalBudget d J L k m R hd hJ hbudget tensor rowsA rowsB
    cover (s : Set E) (fun x hx => ((rectStackStations A B x).mp hx).1)
      (fun x hx => ((rectStackStations A B x).mp hx).2)
  rw [Submodule.span_eq] at h
  exact h
end Q484.Tensor

