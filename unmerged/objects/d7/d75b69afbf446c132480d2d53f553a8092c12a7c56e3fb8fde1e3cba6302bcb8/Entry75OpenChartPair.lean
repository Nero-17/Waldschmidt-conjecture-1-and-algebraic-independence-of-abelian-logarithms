import Q484.JointCrystal.Entry75OpenChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Geometry Q484.Mixed WeierstrassCurve.Affine
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

theorem entry75OpenChart {L : Type} [Field L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine L) [W.IsElliptic] [(W.baseChange ℂ).IsElliptic]
    (X : Over (Spec (.of L))) [GrpObj X] [IsCommMonObj X]
    (b : ∀ (F : Type) [Field F] [DecidableEq F] [Algebra L F], fieldRows X F ≃+ (W.baseChange F).Point)
    (j : Spec (.of W.CoordinateRing) ⟶ X.left) [IsOpenImmersion j]
    (o : Spec (.of L) ⟶ X.left)
    (outside : Disjoint (Set.range o) (Set.range j))
    (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap L W.CoordinateRing)))
    (ho : o = (0 : fieldRows X L).toMul.left)
    (coord : ∀ (F : Type) [Field F] [DecidableEq F] [Algebra L F]
      (y : fieldRows X F) (v : W.CoordinateRing →+* F),
      y.toMul.left = Spec.map (CommRingCat.ofHom v) ≫ j →
      affineCoords (W.baseChange F) (b F y) = v ∘ traceRingCoords W) :
    (∀ P, (traceCanonicalChart (RingHom.id L) W j W rfl o outside).point P =
      ((b L).symm P).toMul.left) ∧
    (∀ P, (traceCanonicalChart (algebraMap L ℂ) W j (W.baseChange ℂ) rfl o outside).point P =
      ((b ℂ).symm P).toMul.left) := by
  letI : (W.baseChange L).IsElliptic := inferInstanceAs W.IsElliptic
  exact ⟨entry75OpenChartAt (F:=L) W X (b L) j o outside hj ho (coord L),
    entry75OpenChartAt (F:=ℂ) W X (b ℂ) j o outside hj ho (coord ℂ)⟩

#print axioms entry75OpenChart
end Q484.JointCrystal
