import Q484.Crystal.ExceptionKernelChart
import Q484.Crystal.ExceptionTransportFrame
import Q484.Crystal.ExceptionAlgebraic
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

/-- X is already expressed in the algebraic quaternion model. Its joint
genericity is required after this change of basis. -/
theorem exceptionNeroThree (k : Type) [Field k] [CharZero k]
    {K α ι : Type} [Field K] [Algebra k K]
    (M : α → ι → Frame K) (s : Finset α) (e : Fin s.card ≃ ↥s)
    (A : ι → Frame K) (spanA : Submodule.span K (Set.range A) = ⊤)
    (ha : ∀ d i j, A d i j ∈ Set.range (algebraMap k K))
    (X : Fin s.card → Frame K) (detX : ∀ r, (X r).det = 1)
    (inter : ∀ r d, (X r).transpose * A d = M (e r) d * (X r).transpose)
    (kernel : ∀ p : MvPolynomial (Slots (Fin s.card)) k, aeval (entries X) p = 0 ↔
      p ∈ Ideal.span (Set.range (manyDet (σ:=Fin s.card) k))) :
    Algebra.trdeg k (periodField k (endoEntries M) s) = ((3*s.card : ℕ) : Cardinal) := by
  let order : Fin (3 * s.card) ≃ Fin s.card × Fin 3 :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, Nat.mul_comm])
  have h := exceptionKernelChart k X kernel
  let f := exceptionTransportFrame (M := M) (s := s) e A spanA
    (fun i => (X i).transpose) (fun i => by rw [Matrix.det_transpose, detX]) inter
    (chartIndex (fun _ => true) ∘ order) (h.comp order order.injective)
    1 (by simp) A ha (fun d => by simp)
  apply cmFrameAlgebraic f
  intro d i j
  change A d i j ∈ (⊥ : IntermediateField k K)
  obtain ⟨x,hx⟩ := ha d i j
  rw [← hx]
  exact IntermediateField.algebraMap_mem _ _
#print axioms exceptionNeroThree
end Q484.Crystal
