import Q484.JointCrystal.ManyPairMovingBetaValue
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
theorem manyPairMovingTriple [Algebra K L] [DecidableEq L] (M : ManyNodeVectorModel K)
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
    :
    let T := (v (torsionProjection N (Point.map (W' := W) σ)
      (torsionProjection N (entry75ShortBaseChange W F).symm.toAddMonoidHom
        (torsionProjection N φ Q)))).val
    let E := W.baseChange L
    let P := jetLabelPoint v T
    let C := markedShort (W.c₄/12) (W.c₆/216)
    σ (gridAffineX C (φ Q.val)) = affineCoords E P false + E.b₂/12 ∧
    σ (gridAffineY C (φ Q.val)) = 2*affineCoords E P true + E.a₁ * affineCoords E P false + E.a₃ ∧
    σ (M.value (M.pure β Q.val)) = B T := by
  intro T E P C
  have hQ : P = Point.map (W' := W) σ ((entry75ShortBaseChange W F).symm (φ Q.val)) := by
    unfold P T
    rw [jetLabelPoint_val v _ (v _).property]
    exact congrArg Subtype.val (v.symm_apply_apply _)
  have ha : σ (W.baseChange F).a₁ = E.a₁ := σ.commutes W.a₁
  have hc : σ (W.baseChange F).a₃ = E.a₃ := σ.commutes W.a₃
  have hd : σ (W.baseChange F).b₂ = E.b₂ := by
    change σ (W.map (algebraMap K F)).b₂ = (W.map (algebraMap K L)).b₂
    rw [WeierstrassCurve.map_b₂,WeierstrassCurve.map_b₂,σ.commutes]
  refine ⟨?_,?_,M.manyPairMovingBetaValue W data φ inj compat deg τ β σ D v card B law Q nq⟩
  all_goals
    rw [hQ]
    cases heq : φ Q.val with
    | zero => exact (nq heq).elim
    | some x y h =>
      obtain ⟨_,eq'⟩ := entry75ShortBaseChange_symm_some W F x y h
      rw [eq']
      simp only [C,gridAffineX,gridAffineY,Point.map_some,affineCoords,Bool.false_eq_true,↓reduceIte,
        map_sub,map_mul,map_add,map_div₀,map_ofNat,ha,hc,hd]
      <;> ring
#print axioms manyPairMovingTriple
end
end Q484.JointCrystal.ManyNodeVectorModel
