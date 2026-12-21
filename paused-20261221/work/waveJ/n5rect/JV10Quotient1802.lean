import JV10Inner1720
import N5RectFactor
namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

theorem innerQuotient1802 {K E F T : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Fintype F]
    (d J L k m R : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J)
    (box : Submodule K E) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (F × ↥(jetIndices d J) → K)))
    (first : F × ↥(jetIndices d J) → Prop) :
    let tensor := (differential direction).comp box.subtype
    let inner := fun z : {z : F × ↥(jetIndices d J) //
      z.2.val ∈ jetIndices d (J-L^k*m)} => z.val
    let allRows := LinearMap.pi (fun i =>
      (LinearMap.proj (inner i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor)
    let rowsA := fun z : {z : F × ↥(jetIndices d J) //
      z.2.val ∈ jetIndices d (J-L^k*m) ∧ first z} => z.val
    let rowsB := fun z : {z : F × ↥(jetIndices d J) //
      z.2.val ∈ jetIndices d (J-L^k*m) ∧ ¬ first z} => z.val
    let A := fun i => (LinearMap.proj (rowsA i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let B := fun i => (LinearMap.proj (rowsB i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let S := LinearMap.ker allRows
    (∀ i, ∃ g : (box ⧸ S) →ₗ[K] K, g.comp S.mkQ = A i) ∧
    (∀ j, ∃ g : (box ⧸ S) →ₗ[K] K, g.comp S.mkQ = B j) ∧
    R^18 * finrank K (LinearMap.range tensor) ≤
      R^18 * finrank K (box ⧸ S) + Fintype.card F * (jetIndices d J).card := by
  intro tensor inner allRows rowsA rowsB A B S
  obtain ⟨hs,hbound⟩ := innerStationRank1720 d J L k m R hd hJ hbudget box direction differential first
  change LinearMap.ker ((LinearMap.pi A).prod (LinearMap.pi B)) = S at hs
  have hk (x : box) (hx : x ∈ S) : (∀ i, A i x = 0) ∧ (∀ j, B j x = 0) := by
    apply (rectStackStations A B x).mp
    rw [hs]
    exact hx
  obtain ⟨g,hg⟩ := Q484.n5Rect_common_right_factor A S
    (fun i x hx => LinearMap.mem_ker.mpr ((hk x hx).1 i))
  obtain ⟨f,hf⟩ := Q484.n5Rect_common_right_factor B S
    (fun j x hx => LinearMap.mem_ker.mpr ((hk x hx).2 j))
  refine ⟨fun i => ⟨g i,hg i⟩,fun j => ⟨f j,hf j⟩,?_⟩
  change R^18 * (finrank K (LinearMap.range tensor) + finrank K S) ≤
    R^18 * finrank K box + Fintype.card F * (jetIndices d J).card at hbound
  have hdim := congrArg (fun z : ℕ => R^18 * z) S.finrank_quotient_add_finrank
  rw [Nat.mul_add] at hdim hbound
  omega
end Q484.Tensor

