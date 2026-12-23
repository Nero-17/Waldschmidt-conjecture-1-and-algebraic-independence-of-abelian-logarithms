import Q484.Stopping.RationalIndex
import Q484.Stopping.ReductionRank
namespace Q484.Stopping
open Q484.Main Module

theorem u10Basis {κ ι : Type} [Fintype κ] [Fintype ι]
    (F : Set (κ → ℤ)) (b : Module.Basis ι ℤ (integralSolutions F))
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime] :
    ∃ (C : ∀ p : ↥pool, Submodule (ZMod p.val) (κ → ZMod p.val))
      (a : ∀ p : ↥pool, Module.Basis ι (ZMod p.val) (reducedEquationLattice p.val F)),
      ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (C p) ∧
        finrank (ZMod p.val) (reducedEquationLattice p.val F) = finrank ℚ (equationSpace ℚ F) ∧
        ∀ j k, (a p j : κ → ZMod p.val) k = ((b j : κ → ℤ) k : ZMod p.val) := by
  classical
  choose a ha using fun p : ↥pool =>
    reductionBasis p.val F (integralSolutions F) (integralSolutions_iff F) b
  choose C hC using fun p : ↥pool => exists_isCompl (reducedEquationLattice p.val F)
  refine ⟨C,a,fun p => ⟨hC p,?_,ha p⟩⟩
  rw [rational_equation_rank, Module.finrank_eq_card_basis (a p), Module.finrank_eq_card_basis b]
#print axioms u10Basis
end Q484.Stopping
