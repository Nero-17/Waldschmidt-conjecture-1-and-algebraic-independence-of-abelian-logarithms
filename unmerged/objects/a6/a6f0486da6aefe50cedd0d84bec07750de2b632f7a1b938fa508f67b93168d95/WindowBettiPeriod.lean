import Q484.SingleCrystal.WindowBettiPoint
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def bettiPointCast {U V : WeierstrassCurve.Affine ℂ} (h : U = V) : U.Point ≃+ V.Point := by
  subst V
  exact AddEquiv.refl _

theorem bettiPointCast_some {U V : WeierstrassCurve.Affine ℂ} (h : U = V)
    {x y u v : ℂ} (hx : x = u) (hy : y = v) (a : U.Nonsingular x y) (b : V.Nonsingular u v) :
    bettiPointCast h (.some _ _ a) = .some _ _ b := by
  subst V u v
  rfl

variable {K M L : Type} [Field K] [Field M] [Field L] [Algebra K M] [Algebra K L]
  [Algebra M L] [IsScalarTower K M L] [Algebra L ℂ] [Algebra M ℂ] [IsScalarTower M L ℂ]
  [DecidableEq M] [DecidableEq L] (W : WeierstrassCurve.Affine K)

theorem bettiComplexEq (M L : Type) [Field M] [Field L] [Algebra K M] [Algebra K L]
    [Algebra M L] [IsScalarTower K M L] [Algebra L ℂ] [Algebra M ℂ] [IsScalarTower M L ℂ] :
    (W.baseChange L).baseChange ℂ = (W.baseChange M).baseChange ℂ := by
  change WeierstrassCurve.map (WeierstrassCurve.map W (algebraMap K L)) (algebraMap L ℂ) =
    WeierstrassCurve.map (WeierstrassCurve.map W (algebraMap K M)) (algebraMap M ℂ)
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  ext x
  simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply K M L x,
    ← IsScalarTower.algebraMap_apply M L ℂ]

theorem bettiComplexPoint (y : Point (W.baseChange M)) :
    bettiPointCast (bettiComplexEq W M L)
      (complexPointEmbedding W L (Point.map (W' := W) (IsScalarTower.toAlgHom K M L) y)) =
      complexPointEmbedding W M y := by
  cases y with
  | zero => exact map_zero _
  | some x y h =>
    exact bettiPointCast_some _ (IsScalarTower.algebraMap_apply M L ℂ x).symm
      (IsScalarTower.algebraMap_apply M L ℂ y).symm _ _

variable (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
  (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
local notation "P" => schemePoints B (Over.mk (fieldSpecMap K M))

theorem windowBettiPeriod (d : CurveBetti W L) {N : ℕ} [NeZero N]
    (β : killedBy N P ≃+ ZMod N × ZMod N)
    (matchB : ∀ y, β y = d.basis N (NeZero.ne _) (torsionProjection N
      (b.toAddMonoidHom.comp (towerPoints K M L B)) y))
    (φ : P →+ Point (W.baseChange M))
    (hφ : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K M L) (φ y) =
        b (towerPoints K M L B y)) (v : ℤ × ℤ) :
    complexPointEmbedding W M (φ (β.symm (v.1,v.2)).val) =
      bettiPointCast (bettiComplexEq W M L) (d.exp (d.Λ v / N)) := by
  let y := β.symm (v.1,v.2)
  have h : torsionProjection N (b.toAddMonoidHom.comp (towerPoints K M L B)) y =
      algebraicPeriod W L d.exp d.Λ d.hexp d.hinj d.exactness N (NeZero.ne _) (d.ha N (NeZero.ne _)) v := by
    apply (d.basis N (NeZero.ne _)).injective
    rw [← matchB]
    unfold y CurveBetti.basis algebraicBettiBasis
    rw [AddEquiv.apply_symm_apply, bettiBasis_apply]
  rw [← bettiComplexPoint (L:=L), hφ]
  change bettiPointCast _ (complexPointEmbedding W L
    (torsionProjection N (b.toAddMonoidHom.comp (towerPoints K M L B)) y).val) = _
  rw [h,algebraicPeriod_complex]
  simp [Rat.smul_def, div_eq_mul_inv, mul_comm]

#print axioms windowBettiPeriod
end
end Q484.JointCrystal
