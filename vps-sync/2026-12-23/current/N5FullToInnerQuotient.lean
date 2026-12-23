import JV10RowsA1712
import N5OccurrenceQuotientFactor

namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

theorem n5FullToInnerQuotient {K E F T : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup E]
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
    let H := LinearMap.ker tensor
    H ≤ S ∧
    ∃ (π : (box ⧸ H) →ₗ[K] (box ⧸ S))
      (gFull : I₁ ⊕ I₂ → (box ⧸ H) →ₗ[K] K)
      (gInner : I₁ ⊕ I₂ → (box ⧸ S) →ₗ[K] K),
      Function.Surjective π ∧ π.comp H.mkQ = S.mkQ ∧
      (∀ i, (gFull (.inl i)).comp H.mkQ = A i) ∧
      (∀ j, (gFull (.inr j)).comp H.mkQ = B j) ∧
      (∀ i, (gInner (.inl i)).comp S.mkQ = A i) ∧
      (∀ j, (gInner (.inr j)).comp S.mkQ = B j) ∧
      (∀ z, gFull z = (gInner z).comp π) ∧
      finrank K (box ⧸ S) + finrank K (LinearMap.ker π) =
        finrank K (LinearMap.range tensor) ∧
      ((∀ z : F × ↥(jetIndices d J), z.2.val ∈ jetIndices d (J-L^k*m) →
        (∃ i, left i = z) ∨ (∃ i, right i = z)) →
        R^18 * finrank K (LinearMap.ker π) ≤ Fintype.card F * (jetIndices d J).card) := by
  intro tensor inner allRows A B S H
  have hHS : H ≤ S := by
    intro x hx
    have he : tensor x = 0 := LinearMap.mem_ker.mp hx
    change x ∈ LinearMap.ker allRows
    rw [LinearMap.mem_ker]
    funext i
    exact congrFun he (inner i)
  have hk : H ≤ LinearMap.ker S.mkQ := by
    rw [Submodule.ker_mkQ]
    exact hHS
  let π := H.liftQ S.mkQ hk
  have proj : π.comp H.mkQ = S.mkQ := H.liftQ_mkQ S.mkQ hk
  have surj : Function.Surjective π := by
    intro y
    obtain ⟨x,rfl⟩ := S.mkQ_surjective y
    exact ⟨H.mkQ x,rfl⟩
  obtain ⟨g,ga,gb,_⟩ := boxTensorRows1712 box d J direction differential left right
  obtain ⟨⟨f,fa,fb,_⟩,budget⟩ := n5OccurrenceQuotientFactor d J L k m R
    hd hJ hbudget box direction differential left right hleft hright
  have dim : finrank K (box ⧸ S) + finrank K (LinearMap.ker π) =
      finrank K (LinearMap.range tensor) := by
    have rank := π.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj, finrank_top] at rank
    exact rank.trans (Nat.add_right_cancel
      (H.finrank_quotient_add_finrank.trans tensor.finrank_range_add_finrank_ker.symm))
  refine ⟨hHS,π,g,f,surj,proj,ga,gb,fa,fb,?_,dim,?_⟩
  · intro z
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := H.mkQ_surjective y
    cases z with
    | inl i => exact DFunLike.congr_fun ((ga i).trans (fa i).symm) x
    | inr j => exact DFunLike.congr_fun ((gb j).trans (fb j).symm) x
  · intro cover
    have ht := (budget cover).2.2
    rw [← dim, Nat.mul_add] at ht
    exact Nat.le_of_add_le_add_left ht

#print axioms n5FullToInnerQuotient
end Q484.Tensor
