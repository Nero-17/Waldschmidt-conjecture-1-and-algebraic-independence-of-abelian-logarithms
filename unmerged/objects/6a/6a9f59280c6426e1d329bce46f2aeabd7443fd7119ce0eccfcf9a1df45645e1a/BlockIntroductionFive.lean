import Q484.Main.Introduction25
import Q484.Curve.SectionTwelveFiveCp

namespace Q484.Curve
open Q484.Main Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj Matrix ComplexConjugate
attribute [local instance] fieldPointModule endTensorModule endTensorTower endRatAlgebra
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 250000

theorem blockIntroductionFive25 {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
    [Algebra.IsAlgebraic ℚ F] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F] {d : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] [IsMonHom iso.inv]
    (refs : ClassicalReferences)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (basis : Basis (Fin d) F (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (complement : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety F) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (E : SigmaExponential A basis)
    (simple : modelSimple A B iso)
    {m : ℕ}
    {D : Type} [DivisionRing D] [CharZero D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D) (v : Fin m → B.points)
    {n : ℕ} {σ : Type*} [Fintype σ]
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F)) :
    letI := embedding.toAlgebra
    let log := A.basisLog basis p (PadicComplex p)
    letI := fieldEndBasisModule B F R
    let Γ := (modelInclusion A B iso).range
    let w := fun j => modelInclusion A B iso (v j)
    let U := Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log (PadicComplex p))
    ∀ (P : Basis (Fin m) D (ℚ ⊗[ℤ] B.points)), (∀ i, rationalTensor B.points (v i) = P i) →
    ∃ (a : σ → ℕ) (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
      (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F)),
    (∀ (s : σ) (b : Fin (a s)) (f : B.variety ⟶ B.variety) [IsMonHom f],
      (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩) *
        LinearMap.toMatrix basis basis (factorDifferential A A (fieldEndLift A B iso f)) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F)
        (fieldEnd B F f))) s * (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩)) ∧
    (d = ∑ s, n * a s) ∧ (finrank ℚ D = Fintype.card σ * n ^ 2) ∧  
    finrank (PadicComplex p) (Submodule.span (PadicComplex p) (log '' (Γ : Set A.points))) = ∑ s, n * min (a s) (m*n) ∧
    (∀ x : Fin d → F, (fun i => algebraMap F (PadicComplex p) (x i)) ∈
      Submodule.span (PadicComplex p) (log '' (Γ : Set A.points)) ↔
      ∀ s, m*n < a s → simpleProjection a T s x = 0) ∧
    ((∑ s, n * min (a s) (m*n)) = d → logPreimage Γ log (PadicComplex p) = Set.univ) ∧
    (∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor _ (fieldEnd A F f)) =
        Matrix.toLin' (LinearMap.toMatrix basis basis (factorDifferential A A f))) ∧
    ((∑ s, n * min (a s) (m*n)) < d →
    let S := sigmaFieldSpace m n a ρ.toRingHom (simpleProjection a T)
    (∃ inc : (ℚ ⊗[ℤ] fieldEndRing B F) →ₐ[ℚ] (ℚ ⊗[ℤ] fieldEndRing A F),
      Function.Injective inc ∧
      (∀ (f : B.variety ⟶ B.variety) [IsMonHom f],
        inc (rationalTensor _ (fieldEnd B F f)) =
          rationalTensor _ (fieldEnd A F (fieldEndLift A B iso f))) ∧
      (inc.comp R.symm.toAlgHom).range ≤ S ∧
      (∀ u, u ∈ S ↔ ρ u ∈ Submodule.span F (Set.range fun t : D => ρ (inc (R.symm t)))) ∧
      ((S = (inc.comp R.symm.toAlgHom).range ∧ finrank ℚ U = finrank ℤ B.points ∧
          logPreimage Γ log (PadicComplex p) = divisionSet Γ) ∨
        (finrank ℚ S.toSubmodule = 2 * finrank ℚ D ∧ finrank ℚ U = 2 * finrank ℤ B.points ∧
          ∀ s, a s * finrank ℚ D = d*n))) ∧
    finrank ℚ U = m * finrank ℚ S.toSubmodule ∧
    U = ⨆ i, LinearMap.range (fieldSigmaRow A S w i) ∧
    ∀ y ∈ U, ∃! x : ∀ i, LinearMap.range (fieldSigmaRow A S w i), ∑ i, (x i).val = y) := by
  exact sectionTwelveFiveCp A B iso (introduction25 refs extension comparison boundary plane).2.1 basis p embedding complement E simple R v W

#print axioms blockIntroductionFive25
end Q484.Curve
