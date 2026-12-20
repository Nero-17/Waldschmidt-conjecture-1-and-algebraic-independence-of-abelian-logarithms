import Q484.JointCrystal.Entry75OpenChart
import Q484.JointCrystal.Entry75ChartEquivariance
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Geometry Q484.Mixed Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [DecidableEq L] [Algebra K L]
    (W : WeierstrassCurve.Affine K)
    (X : Over (Spec (.of K))) [GrpObj X] [IsCommMonObj X]
    (b : fieldRows X L ≃+ (W.baseChange L).Point)

def entry75AffineModel : Prop :=
  ∃ j : Spec (.of W.CoordinateRing) ⟶ X.left, IsOpenImmersion j ∧
    Disjoint (Set.range (0 : fieldRows X K).toMul.left) (Set.range j) ∧
    j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K W.CoordinateRing)) ∧
    ∀ (y : fieldRows X L) (v : W.CoordinateRing →+* L),
      y.toMul.left = Spec.map (CommRingCat.ofHom v) ≫ j →
      affineCoords (W.baseChange L) (b y) = v ∘ traceRingCoords W

theorem entry75AffineEquivariance [(W.baseChange L).IsElliptic]
    (model : entry75AffineModel W X b) :
    letI := weierstrassAction W L
    ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y := by
  obtain ⟨j,inst,outside,hj,coord⟩ := model
  exact entry75ChartEquivariance W X b j _ outside
    (entry75OpenChartAt W X b j _ outside hj rfl coord)
#print axioms entry75AffineEquivariance
end Q484.JointCrystal
