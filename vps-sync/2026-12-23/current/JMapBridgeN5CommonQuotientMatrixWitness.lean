import N5OccurrenceQuotientFactor
namespace Q484.Tensor
open Module Q484.Smooth Matrix
open scoped Classical
set_option maxHeartbeats 1200000

-- N5Factor: apply at the rectangular factorization after supplying the physical
-- box, direction, differential, occurrence lists and inner membership proofs.
-- Instantiate both bases there. C is the quotient map, distinct from u.C.
-- Supply joint coverage only for injectivity of the stacked columns and budget.
theorem n5CommonQuotientMatrixWitness {K E F T : Type*} [Field K] [AddCommGroup T] [Module K T] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Fintype F]
    (d J L k m R : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J)
    (box : Submodule K E) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (F × ↥(jetIndices d J) → K)))
    {I₁ I₂ U V : Type*} [Fintype I₁] [Fintype I₂] [Fintype U] [Fintype V]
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
    ∀ (b : Basis U K box) (q : Basis V K (box ⧸ S)),
    ∃ g : I₁ ⊕ I₂ → (box ⧸ S) →ₗ[K] K,
    let C := LinearMap.toMatrix b q S.mkQ
    let P := LinearMap.toMatrix q (Pi.basisFun K I₁) (LinearMap.pi fun i => g (.inl i))
    let M := LinearMap.toMatrix q (Pi.basisFun K I₂) (LinearMap.pi fun i => g (.inr i))
    let X := LinearMap.toMatrix b (Pi.basisFun K I₁) (LinearMap.pi A)
    let Y := LinearMap.toMatrix b (Pi.basisFun K I₂) (LinearMap.pi B)
    P * C = X ∧ M * C = Y ∧ Function.Surjective C.mulVec ∧
    (∀ (D : Matrix I₁ V K) (H : Matrix I₂ V K), D * C = X → H * C = Y → D = P ∧ H = M) ∧
    ((∀ z : F × ↥(jetIndices d J), z.2.val ∈ jetIndices d (J-L^k*m) →
      (∃ i, left i = z) ∨ (∃ i, right i = z)) →
      Function.Injective (fun v : V → K => (P *ᵥ v, M *ᵥ v)) ∧
      finrank K (box ⧸ S) = finrank K (LinearMap.range stack) ∧
      finrank K (box ⧸ S) ≤ finrank K (LinearMap.range tensor) ∧
      R^18 * finrank K (LinearMap.range tensor) ≤
        R^18 * finrank K (box ⧸ S) + Fintype.card F * (jetIndices d J).card) := by
  intro tensor inner allRows A B S stack b q
  obtain ⟨⟨g, ha, hb, ea, eb, _, unique⟩, budget⟩ :=
    n5OccurrenceQuotientFactor d J L k m R hd hJ hbudget box direction differential
      left right hleft hright
  refine ⟨g, ?_⟩
  intro C P M X Y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold P C X
    rw [← LinearMap.toMatrix_comp]
    apply congrArg
    exact LinearMap.ext fun x => funext fun i => DFunLike.congr_fun (ha i) x
  · unfold M C Y
    rw [← LinearMap.toMatrix_comp]
    apply congrArg
    exact LinearMap.ext fun x => funext fun i => DFunLike.congr_fun (hb i) x
  · intro v
    obtain ⟨y, rfl⟩ := q.equivFun.surjective v
    obtain ⟨x, rfl⟩ := S.mkQ_surjective y
    exact ⟨b.repr x, LinearMap.toMatrix_mulVec_repr b q S.mkQ x⟩
  · intro D H
    obtain ⟨p, rfl⟩ := (LinearMap.toMatrix q (Pi.basisFun K I₁)).surjective D
    obtain ⟨m', rfl⟩ := (LinearMap.toMatrix q (Pi.basisFun K I₂)).surjective H
    unfold C X Y
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    intro hp hm
    have ep := (LinearMap.toMatrix b (Pi.basisFun K I₁)).injective hp
    have em := (LinearMap.toMatrix b (Pi.basisFun K I₂)).injective hm
    let f : I₁ ⊕ I₂ → (box ⧸ S) →ₗ[K] K :=
      Sum.elim (fun i => (LinearMap.proj i).comp p) (fun j => (LinearMap.proj j).comp m')
    have ef : f = g := unique f
      (fun i => LinearMap.ext fun x => congrFun (DFunLike.congr_fun ep x) i)
      (fun j => LinearMap.ext fun x => congrFun (DFunLike.congr_fun em x) j)
    unfold P M
    rw [← ef]
    constructor <;> apply congrArg <;> apply LinearMap.ext <;> intro a <;> funext i <;> rfl
  · intro cover
    refine ⟨?_, budget cover⟩
    intro v w
    obtain ⟨y, rfl⟩ := q.equivFun.surjective v
    obtain ⟨z, rfl⟩ := q.equivFun.surjective w
    obtain ⟨x, rfl⟩ := S.mkQ_surjective y
    obtain ⟨u, rfl⟩ := S.mkQ_surjective z
    intro h
    have evalP (a : box) : P *ᵥ q.equivFun (S.mkQ a) =
        (Pi.basisFun K I₁).equivFun ((LinearMap.pi fun i => g (.inl i)) (S.mkQ a)) :=
      LinearMap.toMatrix_mulVec_repr q (Pi.basisFun K I₁) (LinearMap.pi fun i => g (.inl i)) (S.mkQ a)
    have evalM (a : box) : M *ᵥ q.equivFun (S.mkQ a) =
        (Pi.basisFun K I₂).equivFun ((LinearMap.pi fun i => g (.inr i)) (S.mkQ a)) :=
      LinearMap.toMatrix_mulVec_repr q (Pi.basisFun K I₂) (LinearMap.pi fun i => g (.inr i)) (S.mkQ a)
    change (P *ᵥ q.equivFun (S.mkQ x), M *ᵥ q.equivFun (S.mkQ x)) =
      (P *ᵥ q.equivFun (S.mkQ u), M *ᵥ q.equivFun (S.mkQ u)) at h
    rw [evalP, evalP, evalM, evalM] at h
    have hp := (Pi.basisFun K I₁).equivFun.injective (congrArg Prod.fst h)
    have hm := (Pi.basisFun K I₂).equivFun.injective (congrArg Prod.snd h)
    have he : allRows x = allRows u := by
      funext i
      rcases cover i.val i.property with ⟨j, hj⟩ | ⟨j, hj⟩
      · change differential direction x.val i.val = differential direction u.val i.val
        rw [← hj, ← ea, ← ea]
        exact congrFun hp j
      · change differential direction x.val i.val = differential direction u.val i.val
        rw [← hj, ← eb, ← eb]
        exact congrFun hm j
    apply congrArg q.equivFun
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])

#print axioms n5CommonQuotientMatrixWitness
end Q484.Tensor
