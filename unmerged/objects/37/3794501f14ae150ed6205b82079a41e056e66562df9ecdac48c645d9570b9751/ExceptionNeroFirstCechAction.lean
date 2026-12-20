import Q484.Crystal.TraceTransportRowMatrix
namespace Q484.Crystal.NeroFirstCopy
open MulOpposite

theorem firstCechAction {K D H : Type} [Field K] [CharZero K]
    [Ring D] [Algebra ℚ D] [AddCommGroup H] [Module K H]
    (e : (K × K) ≃ₗ[K] H) (p : Dᵐᵒᵖ →+* Module.End K H)
    (hp : Function.Injective p) :
    ∃ ρ : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K, Function.Injective ρ ∧
      ∀ d (L : Module.End K (K × K)), (∀ x, p (op d) (e x) = e (L x)) →
        ρ d = traceTransportRowMatrix L := by
  let T (d : D) := e.symm.toLinearMap.comp ((p (op d)).comp e.toLinearMap)
  let R : D →+* Matrix (Fin 2) (Fin 2) K :=
    { toFun := fun d => traceTransportRowMatrix (T d)
      map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [traceTransportRowMatrix,T]
      map_one' := by
        have he : T 1 = LinearMap.id := by ext x <;> simp [T]
        rw [he, traceTransportRowMatrix_id]
      map_add' := by
        intro x y
        ext i j
        fin_cases i <;> fin_cases j <;> simp [traceTransportRowMatrix,T]
      map_mul' := by
        intro x y
        rw [← traceTransportRowMatrix_comp]
        have he : T (x*y) = (T y).comp (T x) := by
          apply LinearMap.ext
          intro v
          simp [T,op_mul]
        rw [he] }
  refine ⟨R.toRatAlgHom, ?_, ?_⟩
  · intro x y h
    change traceTransportRowMatrix (T x) = traceTransportRowMatrix (T y) at h
    have h0 : T x (1,0) = T y (1,0) := Prod.ext (congrArg (fun A => A 0 0) h)
      (congrArg (fun A => A 0 1) h)
    have h1 : T x (0,1) = T y (0,1) := Prod.ext (congrArg (fun A => A 1 0) h)
      (congrArg (fun A => A 1 1) h)
    apply op_injective
    apply hp
    apply LinearMap.ext
    intro v
    apply e.symm.injective
    have he : T x (e.symm v) = T y (e.symm v) := by
      rw [traceTransportRowMatrix_apply (T x),traceTransportRowMatrix_apply (T y),h0,h1]
    simpa [T] using he
  · intro d L h
    change traceTransportRowMatrix (T d) = _
    apply congrArg traceTransportRowMatrix
    apply LinearMap.ext
    intro x
    simp [T,h]

#print axioms firstCechAction
end Q484.Crystal.NeroFirstCopy
