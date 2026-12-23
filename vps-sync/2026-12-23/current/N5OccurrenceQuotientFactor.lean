import JAB12N5B1

namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

/-- Both occurrence lists descend to the inner quotient even before
coverage is imposed. The disjoint sum keeps each occurrence individually indexed. -/
theorem n5OccurrenceQuotientFactor {K E F T : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Fintype F]
    (d J L k m R : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J)
    (box : Submodule K E) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (F × ↥(jetIndices d J) → K)))
    {I₁ I₂ : Type*}
    (left : I₁ → F × ↥(jetIndices d J)) (right : I₂ → F × ↥(jetIndices d J))
    (hleft : ∀ i, (left i).2.val ∈ jetIndices d (J-L^k*m))
    (hright : ∀ i, (right i).2.val ∈ jetIndices d (J-L^k*m)) :
    let tensor := (differential direction).comp box.subtype
    let inner := fun z : {z : F × ↥(jetIndices d J) //
      z.2.val ∈ jetIndices d (J-L^k*m)} => z.val
    let allRows := LinearMap.pi (fun i =>
      (LinearMap.proj (inner i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor)
    let A := fun i => (LinearMap.proj (left i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let B := fun i => (LinearMap.proj (right i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let S := LinearMap.ker allRows
    let stack := (LinearMap.pi A).prod (LinearMap.pi B)
    (∃ g : I₁ ⊕ I₂ → (box ⧸ S) →ₗ[K] K,
      (∀ i, (g (.inl i)).comp S.mkQ = A i) ∧
      (∀ j, (g (.inr j)).comp S.mkQ = B j) ∧
      (∀ (x : box) i, g (.inl i) (S.mkQ x) = differential direction x.val (left i)) ∧
      (∀ (x : box) j, g (.inr j) (S.mkQ x) = differential direction x.val (right j)) ∧
      (∀ i j, Sum.elim left right i = Sum.elim left right j → g i = g j) ∧
      ∀ f : I₁ ⊕ I₂ → (box ⧸ S) →ₗ[K] K,
        (∀ i, (f (.inl i)).comp S.mkQ = A i) →
        (∀ j, (f (.inr j)).comp S.mkQ = B j) → f = g) ∧
    ((∀ z : F × ↥(jetIndices d J), z.2.val ∈ jetIndices d (J-L^k*m) →
      (∃ i, left i = z) ∨ (∃ i, right i = z)) →
      finrank K (box ⧸ S) = finrank K (LinearMap.range stack) ∧
      finrank K (box ⧸ S) ≤ finrank K (LinearMap.range tensor) ∧
      R^18 * finrank K (LinearMap.range tensor) ≤
        R^18 * finrank K (box ⧸ S) + Fintype.card F * (jetIndices d J).card) := by
  intro tensor inner allRows A B S stack
  constructor
  · let row := fun z : I₁ ⊕ I₂ =>
      (LinearMap.proj (Sum.elim left right z) :
        (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    have hk (z : I₁ ⊕ I₂) : S ≤ LinearMap.ker (row z) := by
      intro x hx
      have hz : allRows x = 0 := LinearMap.mem_ker.mp hx
      cases z with
      | inl i => exact congrFun hz ⟨left i,hleft i⟩
      | inr j => exact congrFun hz ⟨right j,hright j⟩
    let g := fun z => S.liftQ (row z) (hk z)
    have ev (z : I₁ ⊕ I₂) (x : box) :
        g z (S.mkQ x) = tensor x (Sum.elim left right z) := rfl
    refine ⟨g,fun i => S.liftQ_mkQ (row (.inl i)) (hk _),
      fun j => S.liftQ_mkQ (row (.inr j)) (hk _),fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
    · intro i j hij
      apply LinearMap.ext
      intro y
      obtain ⟨x,rfl⟩ := S.mkQ_surjective y
      rw [ev,ev,hij]
    · intro f ha hb
      funext z
      apply LinearMap.ext
      intro y
      obtain ⟨x,rfl⟩ := S.mkQ_surjective y
      cases z with
      | inl i => exact DFunLike.congr_fun (ha i) x
      | inr j => exact DFunLike.congr_fun (hb j) x
  · intro cover
    obtain ⟨he,hr,ht⟩ := occurrenceStackedRankAB d J L k m R hd hJ hbudget
      box direction differential left right hleft hright cover
    change finrank K (box ⧸ S) = finrank K (LinearMap.range stack) at he
    refine ⟨he,?_,?_⟩
    · rw [he]
      exact hr
    · rw [he]
      exact ht

#print axioms n5OccurrenceQuotientFactor
end Q484.Tensor
