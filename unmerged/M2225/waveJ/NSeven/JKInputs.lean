import JKGen
import Q484.AddBounds.Fixed

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open scoped TensorProduct CategoryTheory.MonObj

namespace Q484.Main

attribute [local instance] sectionAlgebra

theorem jkInputs {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B)
    (V : E.total.left.Opens) (W : D.total.left.Opens)
    {σ : Type} (X : σ → Γ(E.total.left, V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (base : (M ⊗[K] Γ(E.total.left, V)) ≃ₐ[M] Γ(D.total.left, W)) :
    Function.Surjective (MvPolynomial.aeval (R := M)
      (fun j => base ((1 : M) ⊗ₜ[K] X j))) := by
  have hx : Algebra.adjoin K (Set.range X) = ⊤ := by
    apply top_unique
    intro a ha
    clear ha
    obtain ⟨f, rfl⟩ := gen a
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      exact Subalgebra.algebraMap_mem _ c
    | add f g hf hg =>
      rw [map_add]
      exact add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hf (Algebra.subset_adjoin (Set.mem_range_self i))
  let ev := MvPolynomial.aeval (R := M) (fun j => base ((1 : M) ⊗ₜ[K] X j))
  have h : Algebra.adjoin M (Set.range (fun j => (1 : M) ⊗ₜ[K] X j)) ≤
      ev.range.comap base.toAlgHom := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    refine ⟨MvPolynomial.X i, ?_⟩
    simp [ev]
  rw [jkGen K M X hx] at h
  intro y
  obtain ⟨z, rfl⟩ := base.surjective y
  exact h (show z ∈ (⊤ : Subalgebra M (M ⊗[K] Γ(E.total.left, V))) from trivial)

end Q484.Main
