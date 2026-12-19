import Q484.Crystal.ExceptionNeroFixedUniqueClosure
import Q484.Crystal.ExceptionNeroFirstManyAlgebraic

namespace Q484.Crystal.NeroFirstCopy
open Module
open scoped TensorProduct

theorem localAlgFrame23 {F K M ι : Type} [Field F] [NormedField K]
    [AddCommGroup M] [Module F M] (σ : F →+* K) (f : Basis ι F M) (x : M) (i : ι) :
    letI : Algebra F K := σ.toAlgebra
    (f.baseChange K).repr ((1 : K) ⊗ₜ[F] x) i ∈ fixedUniqueClosure σ := by
  letI : Algebra F K := σ.toAlgebra
  change (f.baseChange K).repr ((1 : K) ⊗ₜ[F] x) i ∈ closure (Set.range σ)
  apply subset_closure
  refine ⟨f.repr x i, ?_⟩
  change algebraMap F K (f.repr x i) = _
  simp [Basis.baseChange_repr_tmul, Algebra.smul_def]

#print axioms localAlgFrame23
end Q484.Crystal.NeroFirstCopy
