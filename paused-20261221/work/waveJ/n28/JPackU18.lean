import JActualU18
namespace Q484.Main
open Q484.Unnumbered20
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial Matrix
open Q484.OneEquation Q484.Rank Q484.Spectral Q484.Tensor
open scoped Classical CategoryTheory.MonObj
noncomputable section
set_option maxHeartbeats 4000000
theorem heterogeneous_lift_field (refs : ClassicalReferences) (extension : n6SpectralExtension n6CompleteTargets n6CatTargets)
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
      IntermediateField.adjoin K (Set.range fun u : Σ i, Fin (n i) => log u.1 (R u.1) u.2) =
        IntermediateField.adjoin K (Set.range fun u : Σ i, Fin (n i) => log u.1 (R' u.1) u.2)) ∧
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
  obtain ⟨D,hg,log,hlog,hdiff,hrest⟩ :=
    heterogeneous_joint_lifts refs extension boundary seed p hd A G R has
  refine ⟨D,hg,log,hlog,?_,hrest⟩
  intro R' hproj
  obtain ⟨c,hc⟩ := hdiff R' hproj
  let y := fun u : Σ i, Fin (n i) => log u.1 (R u.1) u.2
  let z := fun u : Σ i, Fin (n i) => log u.1 (R' u.1) u.2
  have he (u : Σ i, Fin (n i)) : y u - z u = algebraMap K L (c u.1 u.2) :=
    congrFun (hc u.1) u.2
  change IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range z)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    rw [sub_eq_iff_eq_add.mp (he i)]
    exact add_mem ((IntermediateField.adjoin K (Set.range z)).algebraMap_mem (c i.1 i.2))
      (IntermediateField.subset_adjoin K _ (Set.mem_range_self i))
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    rw [show z i = y i - algebraMap K L (c i.1 i.2) by rw [← he i, sub_sub_cancel]]
    exact sub_mem (IntermediateField.subset_adjoin K _ (Set.mem_range_self i))
      ((IntermediateField.adjoin K (Set.range y)).algebraMap_mem (c i.1 i.2))
end
end Q484.Main
