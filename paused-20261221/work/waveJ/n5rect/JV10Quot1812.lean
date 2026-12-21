import JV10Quotient1802
namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

theorem stackedRank1812 {K E F T : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup E]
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
    let stack := (LinearMap.pi A).prod (LinearMap.pi B)
    finrank K (box ⧸ S) = finrank K (LinearMap.range stack) ∧
    finrank K (LinearMap.range stack) ≤ finrank K (LinearMap.range tensor) ∧
    R^18 * finrank K (LinearMap.range tensor) ≤
      R^18 * finrank K (LinearMap.range stack) + Fintype.card F * (jetIndices d J).card := by
  intro tensor inner allRows rowsA rowsB A B S stack
  have hs := (innerStationRank1720 d J L k m R hd hJ hbudget box direction differential first).1
  change LinearMap.ker stack = S at hs
  have ht : LinearMap.ker tensor ≤ LinearMap.ker stack := by
    intro x hx
    apply (rectStackStations A B x).mpr
    constructor
    · intro i
      exact congrFun (LinearMap.mem_ker.mp hx) (rowsA i)
    · intro j
      exact congrFun (LinearMap.mem_ker.mp hx) (rowsB j)
  have hstack := stack.finrank_range_add_finrank_ker
  have he : finrank K (box ⧸ S) = finrank K (LinearMap.range stack) := by
    rw [hs] at hstack
    exact Nat.add_right_cancel (S.finrank_quotient_add_finrank.trans hstack.symm)
  refine ⟨he,?_,?_⟩
  · have hdim := Submodule.finrank_mono ht
    have hfull := tensor.finrank_range_add_finrank_ker
    omega
  · rw [← he]
    exact (innerQuotient1802 d J L k m R hd hJ hbudget box direction differential first).2.2
end Q484.Tensor
