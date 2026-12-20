import Q484.SingleCrystal.ChainWindowDescend
import Q484.HeightFull.RankStopSectionRowSources
namespace Q484.Height
open Q484.JointCrystal Q484.HeightFull WeierstrassCurve.Affine Q484.Readout Q484.Geometry
open Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Upper Q484.HeightGrid Q484.Crystal
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
theorem rankStopSectionRowBetti {K F L I E : Type} [Field K] [Field F] [Field L] [Algebra K F]
    [Algebra K L] [Algebra F L] [IsScalarTower K F L] [Algebra L ℂ] [Algebra F ℂ] [IsScalarTower F L ℂ]
    [DecidableEq F] [DecidableEq L] [LinearOrder I] [AddCommGroup E]
    (W : WeierstrassCurve.Affine K) (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (d : CurveBetti W L) {N : ℕ} [NeZero N]
    (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K F))) ≃+ ZMod N × ZMod N)
    (matchB : ∀ y, β y = d.basis N (NeZero.ne _) (torsionProjection N
      (b.toAddMonoidHom.comp (towerPoints K F L B)) y))
    (φ : schemePoints B (Over.mk (fieldSpecMap K F)) →+ Point (W.baseChange F))
    (hφ : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (φ y) =
        b (towerPoints K F L B y))
    (π : I → E →+ schemePoints B (Over.mk (fieldSpecMap K F)))
    (Q : E) (mark : ∀ i : I, upperMarks i → schemePoints B (Over.mk (fieldSpecMap K F)))
    (z : I → ℂ) (q : ∀ i : I, upperMarks i → ℂ) :
    let inc := (complexPointEmbedding W L).comp (b.toAddMonoidHom.comp (towerPoints K F L B))
    let u := (bettiPointCast (bettiComplexEq W F L)).toAddMonoidHom.comp d.exp
    (∀ i, inc (π i Q) = d.exp (z i / N)) →
    (∀ i j, d.exp (q i j) = inc (mark i j)) →
    (∀ v : ℤ × ℤ, inc (β.symm (v.1,v.2)).val = d.exp (d.Λ v / N)) ∧
    (∀ i, complexPointEmbedding W F (φ (π i Q)) = u (z i / N)) ∧
    (∀ v : ℤ × ℤ, complexPointEmbedding W F (φ (β.symm (v.1,v.2)).val) = u (d.Λ v / N)) ∧
    (∀ i j, u (q i j) = complexPointEmbedding W F (φ (mark i j))) := by
  intro inc u hq hp
  have cast (y : schemePoints B (Over.mk (fieldSpecMap K F))) :
      bettiPointCast (bettiComplexEq W F L) (inc y) = complexPointEmbedding W F (φ y) := by
    rw [← bettiComplexPoint (L:=L), hφ]
    rfl
  have period := windowBettiPeriod W B b d β matchB φ hφ
  refine ⟨fun v => (bettiPointCast (bettiComplexEq W F L)).injective ((cast _).trans (period v)),
    fun i => (cast _).symm.trans (congrArg (bettiPointCast (bettiComplexEq W F L)) (hq i)),period,
    fun i j => (congrArg (bettiPointCast (bettiComplexEq W F L)) (hp i j)).trans (cast _)⟩
#print axioms rankStopSectionRowBetti
end Q484.Height

