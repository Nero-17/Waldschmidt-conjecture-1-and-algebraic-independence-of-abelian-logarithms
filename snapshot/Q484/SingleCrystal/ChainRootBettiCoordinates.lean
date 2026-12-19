import Q484.SingleCrystal.ChainNodeBettiHeight
import Q484.SingleCrystal.WindowBettiPeriod
import Q484.HeightFull.GridAffineValue
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.SigmaPeriods WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L] [Algebra L ℂ] [Algebra F ℂ] [IsScalarTower F L ℂ]
    [DecidableEq L] (W : WeierstrassCurve.Affine K) (d : CurveBetti W L)
theorem chainRootBettiCoordinates {S X Y : ℂ → ℂ} :
    let cast := bettiPointCast (bettiComplexEq W F L)
    let u := cast.toAddMonoidHom.comp d.exp
    let log := fun a => Function.invFun u (complexPointEmbedding W F a)
    let inc := cast.symm.toAddMonoidHom.comp (complexPointEmbedding W F)
    let ground := (complexPointEmbedding W L).comp (abscissaPoint W (algebraMap K L))
    (∀ z, S z ≠ 0 → ∃ h, u z = Point.some (X z) (Y z/2) h) →
    (∀ z, S z = 0 ↔ d.exp z = 0) →
    (∀ a, inc (abscissaPoint W (algebraMap K F) a) = ground a) ∧
    (∀ a, d.exp (log a) = inc a) ∧ Function.Injective inc ∧
    (∀ a z, d.exp z = inc a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) ∧
    (∀ a z, d.exp z = inc a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y z) := by
  intro cast u log inc ground aff zeros
  have onto : Function.Surjective u := cast.surjective.comp d.hexp
  have eq (z : ℂ) (a : Point (W.baseChange F)) :
      d.exp z = inc a ↔ u z = complexPointEmbedding W F a :=
    cast.eq_symm_apply
  have hz (z : ℂ) : S z = 0 ↔ u z = 0 :=
    (zeros z).trans (map_eq_zero_iff cast cast.injective).symm
  refine ⟨?_,fun a => (eq _ a).mpr (Function.rightInverse_invFun onto _),
    cast.symm.injective.comp (complexPointEmbedding_injective W F),?_,?_⟩
  · intro a
    apply cast.injective
    change cast (cast.symm _) = _
    rw [cast.apply_symm_apply]
    cases a with
    | zero => exact (map_zero cast).symm
    | some x y h =>
      exact (bettiPointCast_some _ (congrArg (algebraMap L ℂ) (IsScalarTower.algebraMap_apply K F L x) |>.trans
        (IsScalarTower.algebraMap_apply F L ℂ _).symm) (congrArg (algebraMap L ℂ)
        (IsScalarTower.algebraMap_apply K F L y) |>.trans (IsScalarTower.algebraMap_apply F L ℂ _).symm) _ _).symm
  · intro a z e ha
    have hx := (gridAffineXY W u aff hz a z ((eq z a).mp e) ha).2.1
    cases a <;> exact hx
  · intro a z e ha
    have hy := (gridAffineXY W u aff hz a z ((eq z a).mp e) ha).2.2
    cases a <;> exact hy
#print axioms chainRootBettiCoordinates
end Q484.JointCrystal
