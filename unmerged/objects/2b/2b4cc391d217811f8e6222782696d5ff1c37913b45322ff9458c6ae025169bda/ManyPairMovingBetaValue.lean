import Q484.JointCrystal.ManyPairMovingBetaActual
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Q484.Height.SigmaPeriods Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
variable {K F L k R : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] [Field L] [CharZero L] [Field k] [DecidableEq k] [CommRing R]
    {N : ℕ} [NeZero N]
theorem manyPairMovingBetaValue [Algebra K L] (M : ManyNodeVectorModel K)
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (data : MarkedArchClassical M.E M.e M.s M.c (W.c₄/12))
    (φ : M.A.pointsOver F →+ Point ((markedShort (W.c₄/12) (W.c₆/216)).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1) (τ : F →ₐ[K] ℂ)
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (σ : F →ₐ[K] L)
    (D : WeierstrassCurve k)
    (v : killedBy N (W.baseChange L).Point ≃+ killedBy N D.toAffine.Point)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (B : D.toAffine.Point → L) (law : JetModelSlopeLaw D (W.baseChange L) v B)
    (Q : killedBy N (M.A.pointsOver F)) (nq : φ Q.val ≠ 0)
    : σ (M.value (M.pure β Q.val)) = B (v (torsionProjection N (Point.map (W' := W) σ)
      (torsionProjection N (entry75ShortBaseChange W F).symm.toAddMonoidHom
        (torsionProjection N φ Q)))).val := by
  let T := (v (torsionProjection N (Point.map (W' := W) σ)
      (torsionProjection N (entry75ShortBaseChange W F).symm.toAddMonoidHom
        (torsionProjection N φ Q)))).val
  refine Eq.trans (M.manyPairMovingBetaActual W data φ inj compat deg τ β σ
    (PowerSeries.constantCoeff : PowerSeries L →+* L) D v card B law Q nq
    (PowerSeries.C (W.baseChange L).a₁) (PowerSeries.C (B T - (W.baseChange L).a₁/2))
    (PowerSeries.constantCoeff_C _) (PowerSeries.constantCoeff_C _)) ?_
  rw [PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_C,sub_add_cancel]
#print axioms manyPairMovingBetaValue
end
end Q484.JointCrystal.ManyNodeVectorModel
