import JStage1631JetBudget
import N5RectStack
namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

theorem recovery000JointJetLoss {K E ι κ F : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Fintype F]
    (d J L k m R : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J)
    (tensor : E →ₗ[K] (F × ↥(jetIndices d J) → K))
    (rowsA : ι → F × ↥(jetIndices d J)) (rowsB : κ → F × ↥(jetIndices d J))
    (hcover : ∀ z : F × ↥(jetIndices d J), z.2.val ∈ jetIndices d (J-L^k*m) →
      z ∈ Set.range rowsA ∨ z ∈ Set.range rowsB) :
    let A := fun i => (LinearMap.proj (rowsA i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let B := fun j => (LinearMap.proj (rowsB j) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let joint := (LinearMap.pi A).prod (LinearMap.pi B)
    let s := LinearMap.ker joint
    (∀ x, x ∈ s ↔ (∀ i, tensor x (rowsA i) = 0) ∧ (∀ j, tensor x (rowsB j) = 0)) ∧
    finrank K (LinearMap.range joint) + finrank K s = finrank K E ∧
    R^18 * finrank K (LinearMap.range tensor) ≤
      R^18 * finrank K (LinearMap.range joint) + Fintype.card F * (jetIndices d J).card := by
  intro A B joint s
  have hs : ∀ x, x ∈ s ↔ (∀ i, tensor x (rowsA i) = 0) ∧
      (∀ j, tensor x (rowsB j) = 0) := fun x => rectStackStations A B x
  have hr := joint.finrank_range_add_finrank_ker
  refine ⟨hs,hr,?_⟩
  have h := stationJetTerminalBudget d J L k m R hd hJ hbudget tensor rowsA rowsB
    (fun z ha hb hz => (hcover z hz).elim ha hb) (s : Set E)
    (fun x hx => ((hs x).mp hx).1) (fun x hx => ((hs x).mp hx).2)
  rw [Submodule.span_eq, ← hr, Nat.mul_add (R^18) (finrank K (LinearMap.range tensor)), Nat.mul_add (R^18) (finrank K (LinearMap.range joint)), Nat.add_right_comm
    (R^18 * finrank K (LinearMap.range joint))] at h
  exact Nat.le_of_add_le_add_right h

end Q484.Tensor
