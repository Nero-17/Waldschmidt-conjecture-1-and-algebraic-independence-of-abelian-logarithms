import Q484.JointCrystal.Entry75SchemeCast
import Q484.Height.WeierstrassAction
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Geometry Q484.Mixed Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem entry75ChartEquivariance {K L : Type} [Field K] [Field L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve.Affine K) [(W.baseChange L).IsElliptic]
    (X : Over (Spec (.of K))) [GrpObj X] [IsCommMonObj X]
    (b : fieldRows X L ≃+ (W.baseChange L).Point)
    (j : Spec (.of W.CoordinateRing) ⟶ X.left) [IsOpenImmersion j]
    (o : Spec (.of K) ⟶ X.left)
    (outside : Disjoint (Set.range o) (Set.range j))
    (chart : ∀ P, (traceCanonicalChart (algebraMap K L) W j (W.baseChange L) rfl o outside).point P =
      (b.symm P).toMul.left) :
    letI := weierstrassAction W L
    ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y := by
  letI := weierstrassAction W L
  intro g y
  by_cases h : b y = 0
  · have hy : y = 0 := b.injective (h.trans (map_zero b).symm)
    rw [hy,smul_zero,map_zero,smul_zero]
  obtain ⟨f,hf,ep⟩ := trace_ring_point_surj (algebraMap K L) W (W.baseChange L) rfl (b y) h
  let u := g.toAlgHom.toRingHom.comp f
  have hu : ∀ z, u (algebraMap K W.CoordinateRing z) = algebraMap K L z := by
    intro z
    change g (f _) = _
    rw [hf,g.commutes]
  have e : g • b y = traceRingPoint (algebraMap K L) W (W.baseChange L) rfl u hu := by
    rw [← ep]
    rfl
  apply b.symm.injective
  rw [b.symm_apply_apply]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [← chart,e,TraceFiberChart.affine]
  change Spec.map (CommRingCat.ofHom g.toAlgHom.toRingHom) ≫ y.toMul.left = _
  have ey := chart (b y)
  rw [b.symm_apply_apply,← ep,TraceFiberChart.affine] at ey
  rw [← ey,← Category.assoc,← Spec.map_comp]
  rfl

#print axioms entry75ChartEquivariance
end Q484.JointCrystal
