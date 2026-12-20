import Q484.JointCrystal.Entry75SchemeCommL
import Q484.Crystal.TraceCanonicalChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Geometry Q484.Mixed WeierstrassCurve.Affine
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

theorem entry75SchemeCast {L : Type} [Field L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine L) [W.IsElliptic] [(W.baseChange ℂ).toAffine.IsElliptic]
    (X : Over (Spec (.of L))) [GrpObj X] [IsCommMonObj X]
    (bL : fieldRows X L ≃+ W.Point)
    (bC : fieldRows X ℂ ≃+ (W.baseChange ℂ).Point)
    (j : Spec (.of W.CoordinateRing) ⟶ X.left) [IsOpenImmersion j]
    (o : Spec (.of L) ⟶ X.left)
    (outside : Disjoint (Set.range o) (Set.range j))
    (chartL : ∀ P, (traceCanonicalChart (RingHom.id L) W j W rfl o outside).point P =
      (bL.symm P).toMul.left)
    (chart : ∀ P, (traceCanonicalChart (algebraMap L ℂ) W j (W.baseChange ℂ) rfl o outside).point P =
      (bC.symm P).toMul.left) :
    ∀ y, Point.baseChange (W' := W) L ℂ (bL y) = bC (towerPoints L L ℂ X y) := by
  intro y
  by_cases h : bL y = 0
  · have hy : y = 0 := bL.injective (h.trans (map_zero bL).symm)
    rw [hy,map_zero,map_zero,map_zero,map_zero]
  obtain ⟨f,hf,ep⟩ := trace_ring_point_surj (RingHom.id L) W W rfl (bL y) h
  let u := (algebraMap L ℂ).comp f
  have hu : ∀ z, u (algebraMap L W.CoordinateRing z) = algebraMap L ℂ z := by
    intro z
    exact congrArg (algebraMap L ℂ) (hf z)
  have e : Point.baseChange (W' := W) L ℂ (bL y) =
      traceRingPoint (algebraMap L ℂ) W (W.baseChange ℂ) rfl u hu := by
    rw [← ep]
    rfl
  apply bC.symm.injective
  rw [bC.symm_apply_apply]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [← chart,e,TraceFiberChart.affine]
  change _ = Spec.map (CommRingCat.ofHom (algebraMap L ℂ)) ≫ y.toMul.left
  have ey := chartL (bL y)
  rw [bL.symm_apply_apply,← ep,TraceFiberChart.affine] at ey
  rw [← ey,← Category.assoc,← Spec.map_comp]
  rfl

#print axioms entry75SchemeCast
end Q484.JointCrystal
