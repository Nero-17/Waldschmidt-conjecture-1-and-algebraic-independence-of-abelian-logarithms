import JV10Cover1712
import JV10RowsA1712
namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

theorem innerStationRank1720 {K E F T : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup E]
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
    let s := LinearMap.ker ((LinearMap.pi A).prod (LinearMap.pi B))
    s = LinearMap.ker allRows ∧
    R^18 * (finrank K (LinearMap.range tensor) + finrank K (LinearMap.ker allRows)) ≤
      R^18 * finrank K box + Fintype.card F * (jetIndices d J).card := by
  intro tensor inner allRows rowsA rowsB A B s
  have hs : s = LinearMap.ker allRows := by
    ext x
    change x ∈ LinearMap.ker ((LinearMap.pi A).prod (LinearMap.pi B)) ↔ _
    rw [rectStackStations, LinearMap.mem_ker]
    constructor
    · rintro ⟨ha,hb⟩
      funext z
      by_cases h : first z.val
      · exact ha ⟨z.val,z.property,h⟩
      · exact hb ⟨z.val,z.property,h⟩
    · intro hx
      exact ⟨fun z => congrFun hx ⟨z.val,z.property.1⟩,
        fun z => congrFun hx ⟨z.val,z.property.1⟩⟩
  refine ⟨hs,?_⟩
  rw [← hs]
  exact terminalSplitKernel1712 d J L k m R hd hJ hbudget tensor first
end Q484.Tensor

