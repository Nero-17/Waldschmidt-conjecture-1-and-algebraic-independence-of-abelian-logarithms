import JAB12N5B1
namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

theorem stationCoordinateRank108 {K E F T : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Fintype F]
    (d J L k m R : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J)
    (box : Submodule K E) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (F × ↥(jetIndices d J) → K)))
    {I₁ I₂ : Type*}
    (labels : I₁ ⊕ I₂ ≃ F) :
    let jets := {j : ↥(jetIndices d J) // j.val ∈ jetIndices d (J-L^k*m)}
    let left := fun a : I₁ × jets => (labels (.inl a.1), a.2.val)
    let right := fun a : I₂ × jets => (labels (.inr a.1), a.2.val)
    let tensor := (differential direction).comp box.subtype
    let inner := fun z : {z : F × ↥(jetIndices d J) //
      z.2.val ∈ jetIndices d (J-L^k*m)} => z.val
    let allRows := LinearMap.pi (fun i =>
      (LinearMap.proj (inner i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor)
    let A := fun i => (LinearMap.proj (left i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let B := fun i => (LinearMap.proj (right i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let S := LinearMap.ker allRows
    let stack := (LinearMap.pi A).prod (LinearMap.pi B)
    (∀ z : F × ↥(jetIndices d J), z.2.val ∈ jetIndices d (J-L^k*m) →
      z ∈ Set.range left ∨ z ∈ Set.range right) ∧
    finrank K (box ⧸ S) = finrank K (LinearMap.range stack) ∧
    finrank K (LinearMap.range stack) ≤ finrank K (LinearMap.range tensor) ∧
    R^18 * finrank K (LinearMap.range tensor) ≤
      R^18 * finrank K (LinearMap.range stack) + Fintype.card F * (jetIndices d J).card := by
  intro jets left right tensor inner allRows A B S stack
  have cover : ∀ z : F × ↥(jetIndices d J), z.2.val ∈ jetIndices d (J-L^k*m) →
      z ∈ Set.range left ∨ z ∈ Set.range right := by
    rintro ⟨f,j⟩ hj
    obtain ⟨a,rfl⟩ := labels.surjective f
    cases a with
    | inl i => exact Or.inl ⟨(i,⟨j,hj⟩),rfl⟩
    | inr i => exact Or.inr ⟨(i,⟨j,hj⟩),rfl⟩
  exact ⟨cover, occurrenceStackedRankAB d J L k m R hd hJ hbudget box direction
    differential left right (fun i => i.2.property) (fun i => i.2.property) cover⟩
end Q484.Tensor
