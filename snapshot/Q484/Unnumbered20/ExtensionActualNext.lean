import Q484.Main.ExtensionRanks
import Q484.Unnumbered.HeterogeneousRelationsN6
import Q484.Unnumbered.LiftDifferenceN6
namespace Q484.Main
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open Q484.OneEquation Q484.Rank Q484.Spectral Q484.Tensor
open scoped Classical CategoryTheory.MonObj
noncomputable section
set_option maxHeartbeats 4000000
theorem heterogeneous_actual_next (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    {I : Type} [Fintype I]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : I → AbelianVariety K) (G : ∀ i, VectorExtension (A i)) (R : ∀ i, (G i).points)
    {n : I → ℕ} (D : ∀ i, (G i).parameters (Fin (n i))) (hg : ∀ i, (G i).goodParameters (D i)) :
    ∃ log : ∀ i, (G i).points →+ (Fin (n i) → L),
      (∀ i, (G i).normalizedLog p (D i) (log i)) ∧
    (∀ i, ∀ R' : (G i).points,
      (G i).project (fieldSource K) (R i) = (G i).project (fieldSource K) R' →
      ∃ c : Fin (n i) → K, log i (R i) - log i R' = algebraMap K L ∘ c) ∧
    ∃ (B : AbelianVariety K) (E : VectorExtension B), E.universal ∧
    ∃ (d : ℕ) (C : E.parameters (Fin d)) (hc : E.goodParameters C)
      (a : ℕ) (Q : E.points), 0 < a ∧ B.cyclicDense (E.project (fieldSource K) Q) ∧
    ∃ (j : ∀ i, E.total ⟶ (G i).total) (_ : ∀ i, IsMonHom (j i)),
      (∀ i, (G i).project (fieldSource K) (a • R i - E.pointMap (G i) (j i) Q) = 0) ∧
    ∃ c : ∀ i, Fin (n i) → K,
      (∀ i, log i (a • R i - E.pointMap (G i) (j i) Q) = algebraMap K L ∘ c i) ∧
      let M : Matrix (Σ i, Fin (n i)) (Fin d) K := fun u =>
        E.coordinateMatrix C hc ((D u.1).pull (j u.1) (MonObj.one_comp (X := fieldSource K) (j u.1))) u.2
      let y := fun u : Σ i, Fin (n i) => log u.1 (R u.1) u.2
      RingHom.ker (aeval y : MvPolynomial (Σ i, Fin (n i)) K →ₐ[K] L) =
        Ideal.span (affineEquation (fun u : Σ i, Fin (n i) => (a : K)⁻¹ * c u.1 u.2) ''
          {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = M.rank := by

  obtain ⟨log,hl,rest⟩ := heterogeneous_all (universal_from_references refs flux seed)
    (fun B => (refs.dimension B).classification) p hd A G R D hg
  refine ⟨log,hl,?_,rest⟩
  intro i R' he
  exact (lift_log_difference p (G i) (D i) (hg i) (log i) (hl i) (R i) R' he).2

#print axioms heterogeneous_actual_next
end
end Q484.Main
