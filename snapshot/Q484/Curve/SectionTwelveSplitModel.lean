import Q484.Curve.SectionTwelveSplit
import Q484.Curve.SigmaContainsBase
import Q484.Curve.SigmaFieldInclusion
import Q484.Curve.SigmaComplementPolar
import Q484.Curve.ModelSimpleCriterion
import Q484.Curve.SigmaEndSpace

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct Matrix
attribute [local instance] fieldPointModule endTensorModule endRatAlgebra

set_option maxHeartbeats 3000000 in
theorem sectionTwelveSplitModel {k F : Type} [Field k] [Field F] [CharZero F] [Algebra k F] [IsAlgClosed F]
    {D : Type*} [DivisionRing D] [Algebra ℚ D]
    {n d : ℕ} {σ : Type*} [Fintype σ] {τ : Type*} [Fintype τ] [NeZero n]
    (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]
    (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (a : σ → ℕ) (T : (Fin d → F) ≃ₗ[F] ((Σ j, Fin n × Fin (a j)) → F))
    (hT : ∀ (s : σ) (b : Fin (a s)) (f : B.variety ⟶ B.variety) [IsMonHom f],
      (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩) *
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull (fieldEndLift A B iso f)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso f))) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F)
        (fieldEnd B F f))) s * (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩))
    (W' : (F ⊗[ℚ] D) ≃ₐ[F] (τ → Matrix (Fin n) (Fin n) F))
    (b' : τ → ℕ) (U : (Fin d → F) ≃ₗ[F] ((Σ j, Fin n × Fin (b' j)) → F))
    (hU : ∀ (s : τ) (b : Fin (b' s)) (f : B.variety ⟶ B.variety) [IsMonHom f],
      (Matrix.of fun z k => U (Pi.single k 1) ⟨s,z,b⟩) *
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull (fieldEndLift A B iso f)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso f))) =
      W' ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F)
        (fieldEnd B F f))) s * (Matrix.of fun z k => U (Pi.single k 1) ⟨s,z,b⟩)) :
    ∃ e : σ ≃ τ, ∀ s, a s = b' (e s) ∧ ∃ (P : Matrix (Fin n) (Fin n) F)
      (Q : Matrix (Fin (a s)) (Fin (b' (e s))) F) (R : Matrix (Fin (b' (e s))) (Fin (a s)) F),
      IsUnit P ∧ Q * R = 1 ∧ R * Q = 1 ∧ ∀ x,
        simpleProjection b' U (e s) x = P * simpleProjection a T s x * Q := by
  obtain ⟨ρ,deriv⟩ := geometricEndDifferential A C good (sigmaMilneFiniteFlat A)
  obtain ⟨inc,_,hinc⟩ := sigmaFieldInclusion A B iso (sigmaMilneFiniteFlat A)
  exact sectionTwelveSplit a b' T U (fun t => ρ (inc (R.symm t))) W W'
    (sigmaBaseIntertwine A B iso C good R W a T ρ hT deriv inc hinc)
    (sigmaBaseIntertwine A B iso C good R W' b' U ρ hU deriv inc hinc)

end Q484.Curve
