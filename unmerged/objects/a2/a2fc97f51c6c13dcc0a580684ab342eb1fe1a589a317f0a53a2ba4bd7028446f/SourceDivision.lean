import Q484.QuantFull.MixedSourceCenter
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical
open Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.ReceivingFull
noncomputable section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n dim l N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]


theorem sourceDivision (exp : V →+ fieldRows E.total ℂ) (basis : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (σ : L →ₐ[K] ℂ) (Q : vectorPoints E T F) (U : V) (w : T → ℂ)
    (h : vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ)) σ.toRingHom
      (vectorTower E T F L Q) = complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)
        ((N : ℂ)⁻¹ • Sum.elim (basis.symm U) (complexTorusFrame.symm w))) :
    restrictPoints E.total (embeddingArrow σ) (vectorTower E T F L Q).1 = exp ((N:ℂ)⁻¹ • U) ∧
    ∀ r, Complex.exp (w r / N) = σ (algebraMap F L (Q.2.toMul r : F)) := by
  constructor
  · have a := congrArg Prod.fst h
    change _ = exp (basis ((N:ℂ)⁻¹ • basis.symm U)) at a
    rw [map_smul, LinearEquiv.apply_symm_apply] at a
    exact a
  · intro r
    have b := congrArg (fun x => (x.2.toMul r : ℂ)) h
    change σ (algebraMap F L (Q.2.toMul r : F)) =
      Complex.exp ((complexTorusFrame ((N : ℂ)⁻¹ • complexTorusFrame.symm w)) r) at b
    rw [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at b
    exact b.symm

#print axioms sourceDivision
end
end Q484.QuantTheta
