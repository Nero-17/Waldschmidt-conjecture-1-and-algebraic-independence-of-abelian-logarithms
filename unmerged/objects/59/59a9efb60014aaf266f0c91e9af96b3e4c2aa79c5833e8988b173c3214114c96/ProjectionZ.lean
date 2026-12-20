import Mathlib

open Module
namespace Q484.Projection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem zbasis {n : ℕ} (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin n → E) (hv : LinearIndependent ℝ v) (hs : Submodule.span ℤ (Set.range v) = L) :
    n = Module.finrank ℝ E ∧ ∃ b : Basis (Fin n) ℤ L, ∀ i, (b i : E) = v i := by
  subst L
  let b := Basis.span (hv.restrict_scalars' ℤ)
  refine ⟨?_,b,fun i => by simp [b]⟩
  rw [← ZLattice.rank ℝ (Submodule.span ℤ (Set.range v)), finrank_eq_card_basis b,
    Fintype.card_fin]

#print axioms zbasis
end Q484.Projection

