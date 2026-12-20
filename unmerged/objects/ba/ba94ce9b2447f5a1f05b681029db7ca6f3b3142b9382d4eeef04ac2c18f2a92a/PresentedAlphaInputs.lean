import Q484.MixedFull.ArithmeticRows
import Q484.Mixed.MixedPeriodSelection
import Q484.OneEquation.ReceiveLayer

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Q484.QuantTheta
open Q484.Geometry Q484.Main Q484.Mixed Q484.Division Q484.Readout Q484.OneEquation

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem presentedAlphaInputs {K Ω I T V : Type} [Field K] [NumberField K]
    [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosed Ω] [IsAlgClosure K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    [AddCommGroup V] [Module ℂ V]
    {A : AbelianVariety K} (E : VectorExtension A) (refs : MixedArithmeticReferences)
    (M : E.points × Additive (T → Kˣ))
    (ex : V →+ fieldRows E.total ℂ) (onto : Function.Surjective ex)
    (basis : Module.Basis I ℤ ex.ker)
    (comparison : (ℂ ⊗[ℤ] ex.ker) ≃ₗ[ℂ] V)
    (inc : ∀ x : ex.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V))
    (co : V ≃ₗ[ℂ] (I → ℂ)) :
    let ω := (2 : ℂ) * Real.pi * Complex.I
    ∃ (frame : (I → ℂ) ≃ₗ[ℂ] V) (y : V) (w : T → ℂ),
      (∀ i, frame (Pi.single i 1) = (basis i : V)) ∧
      (∀ z, ex (frame z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) ∧
      complexProductExp (ex.comp frame.toLinearMap.toAddMonoidHom)
        (Sum.elim (frame.symm y) (complexTorusFrame.symm w)) =
        vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorMarked E T M) ∧
      Function.Surjective (ex.comp frame.toLinearMap.toAddMonoidHom) ∧
      ω ≠ 0 ∧
      (ω • period (T:=T) (LinearMap.toMatrix' (frame.trans co).symm.toLinearMap) ω⁻¹).det ≠ 0 ∧
      ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
        milneMarkedField (A:=A) Ω (E.project _ M.1) S := by
  intro ω
  have hω : ω ≠ 0 := complexTorusPeriod_ne
  obtain ⟨frame,y,ker,hy,_,hframe,hdet,_,_⟩ :=
    marked_period Ω E M.1 ex onto basis comparison inc co hω
  obtain ⟨w,_,marked⟩ := mixed_exp_marked Ω E T M ex frame y hy
  letI : IsGalois K Ω := {}
  obtain ⟨S,hS,hgood⟩ := milneMarkedField_of_normalization Ω A (refs.model A) (refs.normalization Ω A)
  refine ⟨frame,y,w,hframe,ker,marked,onto.comp frame.surjective,hω,?_,S,hS,hgood _⟩
  rw [← inversePeriodChart frame co]
  exact (mixed_det_unit (T:=T) hω _ _ (Matrix.mul_nonsing_inv _ hdet)).ne_zero

#print axioms presentedAlphaInputs
end Q484.QuantTheta
