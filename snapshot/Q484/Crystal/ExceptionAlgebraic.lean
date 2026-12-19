import Q484.JointCrystal.CMReferenceFrame

namespace Q484.Crystal
open Q484.JointCrystal

variable {k K α ι : Type} [Field k] [Field K] [Algebra k K]
    {M : α → ι → Matrix (Fin 2) (Fin 2) K} {s : Finset α}

/-- Section 7.8 with entrywise descent of the reference action to the base field. -/
theorem cmFrameAlgebraic (f : CMFrame k M s)
    (hA : ∀ d i j, f.A d i j ∈ (⊥ : IntermediateField k K)) :
    Algebra.trdeg k (periodField k (endoEntries M) s) = ((3*s.card : ℕ) : Cardinal) := by
  refine cmFrameConditional f f.A ?_ id (fun _ => rfl)
  intro d ξ
  let F : IntermediateField k K := ⊥
  exact F.sum_mem fun i _ => F.sum_mem fun j _ =>
    F.mul_mem (F.algebraMap_mem _) (hA d i j)

#print axioms cmFrameAlgebraic
end Q484.Crystal
