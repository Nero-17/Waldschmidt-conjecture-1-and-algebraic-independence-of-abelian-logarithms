import JV10Quot1812
namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

theorem occurrenceStackedRankAB {K E F T : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Fintype F]
    (d J L k m R : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J)
    (box : Submodule K E) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (F × ↥(jetIndices d J) → K)))
    {I₁ I₂ : Type*}
    (left : I₁ → F × ↥(jetIndices d J)) (right : I₂ → F × ↥(jetIndices d J))
    (hleft : ∀ i, (left i).2.val ∈ jetIndices d (J-L^k*m))
    (hright : ∀ i, (right i).2.val ∈ jetIndices d (J-L^k*m))
    (hcover : ∀ z : F × ↥(jetIndices d J), z.2.val ∈ jetIndices d (J-L^k*m) →
      (∃ i, left i = z) ∨ (∃ i, right i = z)) :
    let tensor := (differential direction).comp box.subtype
    let inner := fun z : {z : F × ↥(jetIndices d J) //
      z.2.val ∈ jetIndices d (J-L^k*m)} => z.val
    let allRows := LinearMap.pi (fun i =>
      (LinearMap.proj (inner i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor)
    let A := fun i => (LinearMap.proj (left i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let B := fun i => (LinearMap.proj (right i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let S := LinearMap.ker allRows
    let stack := (LinearMap.pi A).prod (LinearMap.pi B)
    finrank K (box ⧸ S) = finrank K (LinearMap.range stack) ∧
    finrank K (LinearMap.range stack) ≤ finrank K (LinearMap.range tensor) ∧
    R^18 * finrank K (LinearMap.range tensor) ≤
      R^18 * finrank K (LinearMap.range stack) + Fintype.card F * (jetIndices d J).card := by
  intro tensor inner allRows A B S stack
  have hs : LinearMap.ker stack = S := by
    ext x
    change x ∈ LinearMap.ker ((LinearMap.pi A).prod (LinearMap.pi B)) ↔ x ∈ LinearMap.ker allRows
    rw [rectStackStations,LinearMap.mem_ker]
    constructor
    · rintro ⟨ha,hb⟩
      funext z
      change tensor x z.val = 0
      rcases hcover z.val z.property with ⟨i,hi⟩ | ⟨i,hi⟩
      · rw [← hi]
        exact ha i
      · rw [← hi]
        exact hb i
    · intro hx
      exact ⟨fun i => congrFun hx ⟨left i,hleft i⟩,fun i => congrFun hx ⟨right i,hright i⟩⟩
  have base := stackedRank1812 d J L k m R hd hJ hbudget box direction differential
    (fun z => ∃ i, left i = z)
  have he : finrank K (box ⧸ S) = finrank K (LinearMap.range stack) := by
    have hstack := stack.finrank_range_add_finrank_ker
    rw [hs] at hstack
    exact Nat.add_right_cancel (S.finrank_quotient_add_finrank.trans hstack.symm)
  refine ⟨he,?_,?_⟩
  · rw [← he]
    exact base.1.le.trans base.2.1
  · rw [← he]
    exact base.2.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ base.1.ge) _)
end Q484.Tensor
