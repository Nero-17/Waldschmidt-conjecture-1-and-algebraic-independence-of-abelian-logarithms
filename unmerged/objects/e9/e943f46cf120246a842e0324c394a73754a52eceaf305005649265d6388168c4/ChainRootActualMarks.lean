import Q484.SingleCrystal.ChainRootActualAffine
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.SingleCrystal.WindowBettiPeriod
namespace Q484.JointCrystal
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout WeierstrassCurve.Affine
open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.FourierCut Q484.Mixed Q484.HeightGrid Q484.Height Q484.HeightFull Q484.Upper Q484.Crystal Q484.Local
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
variable {K F L I : Type} [Field K] [Field F] [Field L] [LinearOrder I]
  [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
  [Algebra L ℂ] [Algebra F ℂ] [IsScalarTower F L ℂ] [DecidableEq L]
  {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

theorem chainRootActualMarks (F : Type) [Field F] [Algebra K F]
    (π : I → (G ⟶ B)) [∀ i, IsMonHom (π i)] (R : schemePoints G (fieldSource K))
    (m : I → ℤ) :
    let P₀ := restrictPoints G (fieldPointArrow K F) R
    let marks := fun i => m i • markedGroundMap (π i) R
    let mark := fun (i : I) (j : upperMarks i) => m j.val • mapFieldPoints (π j.val) P₀
    (∀ i j, mark i j = restrictPoints B (fieldPointArrow K F) (marks j.val)) ∧
    (∀ i j, mark i j = m j.val • mapFieldPoints (π j.val) P₀) := by
  intro P₀ marks mark
  refine ⟨?_,fun _ _ => rfl⟩
  intro i j
  unfold marks
  exact ((map_zsmul _ _ _).trans (congrArg (fun v => m j.val • v) (markedOrbitNatural F (π j.val) R))).symm

theorem chainRootActualMarksWindow (W : WeierstrassCurve.Affine K)
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (φ : schemePoints B (Over.mk (fieldSpecMap K F)) →+ Point (W.baseChange F))
    (hφ : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (φ y) =
        b (towerPoints K F L B y))
    (d : CurveBetti W L)
    (mark : ∀ i : I, upperMarks i → schemePoints B (Over.mk (fieldSpecMap K F)))
    (u : I → ℂ →+ Point ((W.baseChange F).baseChange ℂ))
    (q : ∀ i : I, upperMarks i → ℂ)
    (um : ∀ i z, u i z = bettiPointCast (bettiComplexEq W F L) (d.exp z))
    (hw : ∀ i j, u i (q i j) = complexPointEmbedding W F (φ (mark i j))) :
    ∀ i j, complexPointEmbedding W L (b (towerPoints K F L B (mark i j))) =
      d.exp (q i j) := by
  intro i j
  apply (bettiPointCast (bettiComplexEq W F L)).injective
  rw [← hφ,bettiComplexPoint,← um i,hw]
#print axioms chainRootActualMarks
#print axioms chainRootActualMarksWindow
end Q484.JointCrystal
