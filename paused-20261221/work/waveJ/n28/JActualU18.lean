import U28CanonicalOrdinary
import Q484.Unnumbered20.ExtensionActualNext

namespace Q484.Main
open Q484.Unnumbered20
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open Q484.OneEquation Q484.Rank Q484.Spectral Q484.Tensor
open scoped Classical CategoryTheory.MonObj
noncomputable section
set_option maxHeartbeats 4000000
theorem heterogeneous_joint_lifts (refs : ClassicalReferences) (extension : n6SpectralExtension n6CompleteTargets n6CatTargets)
    (boundary : n6PricedBoundary n6CompleteTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    {I : Type} [Fintype I]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : I → AbelianVariety K) (G : ∀ i, VectorExtension (A i)) (R : ∀ i, (G i).points)
    {n : I → ℕ} (has : ∀ i, ∃ D : (G i).parameters (Fin (n i)), (G i).goodParameters D) :
    ∃ D : ∀ i, (G i).parameters (Fin (n i)), (∀ i, (G i).goodParameters (D i)) ∧
    ∃ log : ∀ i, (G i).points →+ (Fin (n i) → L),
      (∀ i, (G i).normalizedLog p (D i) (log i)) ∧
    (∀ R' : ∀ i, (G i).points,
      (∀ i, (G i).project (fieldSource K) (R i) = (G i).project (fieldSource K) (R' i)) →
      ∃ c : ∀ i, Fin (n i) → K, ∀ i, log i (R i) - log i (R' i) = algebraMap K L ∘ c i) ∧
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
  choose D hg using has
  obtain ⟨log,hlog,hdiff,hrest⟩ :=
    heterogeneous_actual_next refs (u28OrdinaryFlux extension boundary) seed p hd A G R D hg
  refine ⟨D,hg,log,hlog,?_,hrest⟩
  intro R' hproj
  choose c hc using fun i => hdiff i (R' i) (hproj i)
  exact ⟨c,hc⟩

end
end Q484.Main
